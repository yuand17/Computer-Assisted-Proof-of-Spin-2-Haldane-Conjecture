"""Periodic spin-two, exact residuals through cubic response and pairings through degree six."""
import argparse,sys,gc,os,time,json,psutil
from math import factorial
from fractions import Fraction as F
from collections import defaultdict
from hashlib import sha256
from core import HERE,Tensor,Sector,SHA,clean,jwrite,up
from magnetic import Magnetic,combine,scale,norm,norm_linear,dot,GRID
from skeleton import bond_entries,skeleton
from tile_ops import MPO,lifted
from measure4 import refine_root,td,numeric_solve,scalar,residual
from jets import choose,proposals
from wide6 import Wide,tiles,guard
from header6 import header,HEAD_SHA
from proposal6 import LoggedMagnetic
from low_tables import load_low,TABLE4_SHA
from split6 import TABLE_SHA
from core import GAUGE_SHA,LEGS_SHA

def ideals(a,h):
    # Exact nominal inverse coefficients through order h.
    z=[1/a[0]]
    for m in range(1,h+1):z.append(-sum(a[j]*z[m-j] for j in range(1,m+1))/a[0])
    w=[[F(1)]+[F(0)]*h]
    for i in range(h):
        w.append([sum(z[r]*w[-1][m-r] for r in range(m+1)) for m in range(h+1)])
    return w

def center(terms):
    parts=[q[0] if c==1 else scale(c,q[0]) for c,q in terms if c]
    while len(parts)>12:parts=[combine(*parts[:12])]+parts[12:]
    return combine(*parts)

class Low(MPO):
    def __init__(self,mag,frozen=False):
        if frozen:
            load_low(self,mag)
            return
        super().__init__(mag)
        self.engine=Wide(mag,True)
        for ell in range(1,4):
            entries,den=bond_entries(ell,3)[3]
            n=ell+1
            for adj in (True,False):
                p,q,c=skeleton(entries,den,n if adj else 0)
                assert set(c)=={(0,0)} and abs(c[0,0])<1000
                self.actions[ell,3,adj]=(p if adj else q,c[0,0])
    def layer(self,atoms,layer,adj=False):return self.engine.layer(atoms,layer,adj)

def prepare_side(sec,mag,low,z,d,e,adj,a,p,tick):
    op=sec.T if adj else sec
    inv=ideals(a,p)
    vectors=[z];ordinary=[td(z,mag,adj)]
    acts={}
    rr=[residual((1,ordinary[0]),(-a[0],z))]
    for h in range(1,p+1):
        f=[]
        for j,x in enumerate(vectors):
            f.append((-a[h-j],x))
            for k in range(1,h-j+1):
                for ell in range(1,k+1):
                    key=(j,ell,k)
                    if key not in acts:acts[key]=low.action(ell,k,x,adj)
                    f.append((inv[ell][h-j-k],acts[key]))
        u0=None if mag.replay else numeric_solve(op,a[0],d,e,mag.extract(sec,center(f)),1.e-11)
        u=lifted(mag.embed(sec,u0))
        tu=td(u,mag,adj)
        if h<=2:
            du=None
            if not mag.replay:
                diff=center(f+[(1,tu),(-a[0],u)])
                du=numeric_solve(op,a[0],d,e,mag.extract(sec,diff),1.e-8)
            u=lifted(combine(u[0],mag.embed(sec,du)),F("6e-21"))
            tu=td(u,mag,adj)
        r=residual(*f,(1,tu),(-a[0],u))
        rr.append(r);vectors.append(u);ordinary.append(tu)
        tick(("left" if adj else "right")+f" {h} res {float(r):.3g}")
    return dict(res=rr,norms=[up(z[1]+z[2]) for z in vectors]),vectors,ordinary,acts

def get_base(sec,mag,low,cols,loc,prior,p,tick):
    if mag.replay:
        xd=yd=None
        x0=mag.embed(sec,None);y0=mag.embed(sec,None)
        x=lifted(combine(x0,mag.embed(sec,None)),F("6e-21"))
        y=lifted(combine(y0,mag.embed(sec,None)),F("6e-21"))
    else:
        xd,yd=choose(cols,loc)
        x,y=refine_root(sec,mag,xd,yd)
    a=[dot(y[0],td(x,mag,False)[0])/dot(y[0],x[0])]+[F(v[0]) for v in prior[1:p+1]]
    left,L,TL,AL=prepare_side(sec,mag,low,y,yd,xd,True,a,p,tick)
    right,R,TR,AR=prepare_side(sec,mag,low,x,xd,yd,False,a,p,tick)
    pairs={"00:I":scalar(y,x)}
    if p in (2,3):
        for i in range(p+1):
            for j in range(p+1):
                pairs[f"{i}{j}:I"]=scalar(L[i],R[j])
                pairs[f"{i}{j}:T"]=scalar(L[i],TR[j])
                for k in range(1,min(p,6-i-j)+1):
                    for ell in range(1,k+1):
                        key=f"{i}{j}:{ell}{k}"
                        if (j,ell,k) in AR:pairs[key]=scalar(L[i],AR[j,ell,k])
                        elif (i,ell,k) in AL:pairs[key]=scalar(AL[i,ell,k],R[j])
    u=dict(a=a,left=left,right=right,pairs=pairs)
    return u,L,R

def main():
    par=argparse.ArgumentParser()
    par.add_argument("labels",nargs="+")
    par.add_argument("--method",choices=("exact","hybrid","short"),default="exact")
    par.add_argument("--output",default="measured6.json")
    par.add_argument("--resume",action="store_true")
    par.add_argument("--archive",action="store_true",help="store proposed coordinates in this round's scratch directory")
    par.add_argument("--compare",choices=("base","four","all"),help="remeasure without altering the accepted JSON")
    par.add_argument("--require-frozen",action="store_true",help="abort rather than using a solver as proposer")
    par.add_argument("--seconds",type=int,default=3600)
    args=par.parse_args()
    assert args.method in ('exact','short'), 'Use the integer acceptance path.'
    assert 0<args.seconds<=14400
    guard(args.seconds)
    out=HERE/args.output
    assert out.resolve().parent==HERE
    record={}
    if out.exists():
        assert args.resume
        record=json.loads(out.read_text())
    integer=args.method!="hybrid";p=2 if args.method=="short" else 3
    frozen=header();prior=frozen["nominal"];loc=frozen["locations"]
    if args.method=="short":
        from low_initial import low as initial_low
        prior.update(initial_low())
    t=Tensor();mag=LoggedMagnetic(t);low=Low(mag,frozen=True)
    engine=Wide(mag,integer);table={**low.tiles,**tiles()}
    cache={}
    for label in args.labels:
        if args.compare:
            assert label in record and record[label]["complete"]
        elif label in record and record[label]["complete"]:
            print("already complete",label,flush=True)
            continue
        gc.collect()
        assert psutil.virtual_memory().available>5*2**30
        start=time.monotonic()
        def tick(message):
            print(label,message,"seconds",round(time.monotonic()-start,3),
                "peak",int(psutil.Process().memory_info().peak_wset),flush=True)
        s,sign,idx=map(int,label.split(":"))
        sec=Sector(t,s,sign)
        mag.start(sec,label,p)
        if args.require_frozen:assert mag.replay
        if not mag.replay and (s,sign) not in cache:cache[s,sign]=proposals(sec)
        vals,L,R=get_base(sec,mag,low,cache.get((s,sign)),loc[label],prior[label],p,tick)
        tag=sha256(json.dumps(clean(vals),sort_keys=True).encode()).hexdigest()
        if label in record:
            old=record[label]
            assert old["sha"]==SHA and old["base"]==tag and old["method"]==args.method
            assert old.get("gram")=="integer" and old["tables"]==TABLE_SHA and old["heads"]==HEAD_SHA
            assert old["gauge"]==GAUGE_SHA and old["legs"]==LEGS_SHA
            if not args.compare:
                assert old["low_tables"]==TABLE4_SHA
                vals["pairs"].update(old["values"]["pairs"])
        coordinates=mag.finish(tag,args.archive)
        tick(f"base {tag} columns {coordinates} replay {mag.replay}")
        if label in record and "coordinates" in record[label]:
            assert coordinates==record[label]["coordinates"]
        if args.compare=="base":
            tick("BASE MATCH")
            continue
        def save(done):
            if args.compare:return
            record[label]=dict(values=vals,method=args.method,sha=SHA,base=tag,complete=done,
                          coordinates=coordinates,low_tables=TABLE4_SHA,
                          heads=HEAD_SHA,tables=TABLE_SHA,gauge=GAUGE_SHA,legs=LEGS_SHA,gram=("integer" if integer else "hybrid"),
                          elapsed=round(time.monotonic()-start,3),peak=int(psutil.Process().memory_info().peak_wset))
            tmp=out.with_suffix(".partial")
            jwrite(tmp,record)
            tmp.replace(out)
        save(False)
        tick("base saved")
        if p==3:
            for k in range(1,5 if args.compare=="four" else 7):
                for ell in range(1,k+1):
                    need=[(i,j) for i in range(4) for j in range(4)
                          if i+j+k<=6 and f"{i}{j}:{ell}{k}" not in vals["pairs"]]
                    if not need:continue
                    assert psutil.virtual_memory().available>5*2**30
                    a=engine.pair(table[ell,k],L,R,need)
                    for (i,j),v in a.items():vals["pairs"][f"{i}{j}:{ell}{k}"]=v
                    save(False)
                    err=max(float(z[1]) for z in a.values())
                    tick(f"tile {ell}{k} {len(a)} pairs max err {err:.4g}")
                    gc.collect()
        del L,R
        if args.compare:
            have=clean(vals);expected=old["values"]
            if args.compare=="four":
                expected={**expected,"pairs":{k:v for k,v in expected["pairs"].items() if k[-1] in "IT1234"}}
            assert have==expected
            tick("MATCH "+args.compare)
        else:
            save(True);tick("COMPLETE")
if __name__=="__main__":main()
