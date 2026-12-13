"""Independent 10 -> 164 -> 224 -> 312 scalar verification.

Requires the separate seed10.cpp positive comparison at ten, physical 2/n
gap and density monotonicity. All matrix observations are independently
bounded data, not trusted spectral claims. See README.md for the interface.
"""
import argparse, hashlib, json, time
from pathlib import Path
from math import comb, isqrt
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable asserts")
HERE = Path(__file__).resolve().parent
K = Q("4.76124821542906")
K0 = Q("4.76124819623059")
S = 1<<62
G = 1<<180
EARLY = dict(zip((12,14,16,18,20,24,28,32,36,38),
                 (277800,233200,200100,174200,153900,125900,106700,91000,81500,83400)))
INTERMEDIATE = dict(zip((*range(40,66,2),68,72,78,86,100,122,146,164),
                        (77100,72600,68400,64500,60900,57600,54500,51600,48900,46200,
                         43700,41300,39000,34700,30900,25900,20600,14100,8700,6300,6068)))
INPUTS = {}

def read(fname,tag=None):
    raw = fname.read_bytes()
    key=tag or fname.name
    assert key not in INPUTS
    INPUTS[key]=hashlib.sha256(raw).hexdigest()
    def nodup(items):
        d=dict(items)
        assert len(d)==len(items)
        return d
    return json.loads(raw,object_pairs_hook=nodup,parse_float=Q)

def floor(x):
    return Q(x*G//1,G)
def ceil(x):
    return -floor(-x)
def sqrtdown(x):
    assert x>=0
    return Q(isqrt((x*G**2)//1),G)
def sqrtup(x):
    return sqrtdown(x)+Q(1,G)
def fixed(x,d=21,lower=False):
    scale=10**d
    m=x*scale//1 if lower else -((-x*scale)//1)
    a,b=divmod(abs(m),scale)
    return ("-" if m<0 else "")+f"{a}.{b:0{d}d}"
def shown(x,d=24):
    return [fixed(x[0],d,True),fixed(x[1],d)]

def dimensions(mults):
    # One basis vector per unordered pair of virtual summands.  A diagonal
    # has a fixed parity. Distinct pairs give both possible exchange signs.
    levels=[j for j,d in enumerate(mults) for _ in range(d)]
    for s in range(2*max(levels)+1):
        cnt=sum(abs(i-j)<=s<=i+j for t,i in enumerate(levels) for j in levels[:t])
        singles=sum(2*i>=s for i in levels)
        for e in (-1,1):
            yield (s,e),cnt+singles*(e==(-1)**s)

def short_terms(a):
    den=a["moment_denominator"]
    assert den>0 and a["sha"]=="b3f692ac5acf3d5f166ab1f944e1dd66daff2c23f84f9aa4c46ae0ce1014dbc1"
    return {n:[(Q(l,den),Q(u,den)) for l,u in a["results"][str(n)]["outer_numerators"]]
            for n in EARLY}

def overlap(a,b):
    assert set(a)==set(b)
    nchecked=0
    for n in a:
        for x,y in zip(a[n],b[n],strict=True):
            assert max(x[0],y[0])<=min(x[1],y[1]),(n,x,y)
            nchecked+=1
    return nchecked

def endpoint(y,n,shift=K,t=Q(0)):
    # Form the physical quadratic and the two copies of the trial filter
    # as a polynomial by successive multiplication by linear factors.
    a=n*(K-shift)-y
    factors=[(a,1),(a-Q(2,n),1)]
    if t: factors+=[(1,-t)]*2
    poly=[Q(1)]
    for c,b in factors:
        poly=[c*x+b*z for x,z in zip(poly+[0],[0]+poly)]
    return poly

def transition(n,prev,target,moments,transcript,shift=K,t=Q(0)):
    x0=n*prev
    assert n%2==0 and x0<target and all(lo<=hi for lo,hi in moments)
    assert moments[0][0]>0
    margins=[]
    for x in (x0,target):
        poly=endpoint(x,n,shift,t)
        upper=sum(max(w*l,w*u) for w,(l,u) in zip(poly,moments,strict=True))
        assert upper<0,(n,x,fixed(upper))
        margins.append(-upper)
    if t:
        assert moments[0][0]-2*t*moments[1][1]+t*t*moments[2][0]>0
    m=[(x*10**12)//1 for x in margins]
    print(f"{n:4d}   {m[0]:14d}   {m[1]:14d}    {target}")
    transcript[n]=dict(incoming=str(x0),target=str(target),filter_t=str(t),shift=str(shift),
                       margin_floor_1e12=m,upper=[fixed(-x,30) for x in margins],
                       moments=[shown(z,34) for z in moments])
    return target/n

def load_middle(path,mults):
    dims={p:n for p,n in dimensions(mults) if n}
    assert len(dims)==37 and sum((2*s+1)*n for (s,e),n in dims.items())==988**2
    blocks={}
    qmax,dmax=0,0
    for (s,e),d in dims.items():
        a=read(path/f"s{s}e{e}.json")
        assert a["v"]==[s,e] and a["d"]==d and 0<d<=7500
        r,h=a["r"],a["h"]
        assert 0<=h<=r<=min(d,300)
        for key in ("gram","res","tt"):
            assert type(a[key])==int and a[key]>=0
        assert len(a["ll"])==2 and all(type(x)==int and x>=0 for x in a["ll"])
        assert not a.get("lambda_e",0)
        if "tensor" in a: assert a["tensor"]==INPUTS["b988.json"]
        gamma=Q(a["gram"],S)
        assert gamma<Q("1e-10")
        eta=ceil(gamma/(1+sqrtdown(1-gamma)))
        delta=ceil(sqrtup(2/(1-gamma))*Q(a["res"],S))
        assert delta<Q("1e-10")
        j=sqrtup(d*r)/2**26
        q=ceil(Q(371,1024)+Q(max(a["ll"]),1<<50)+Q(d,S)+Q(d,1<<51)
               +j*(2*sqrtup(1+gamma)+j))
        assert q<Q(".364")
        qmax,dmax=max(qmax,q),max(dmax,delta)
        for key,cnt in [("lambda",r),("M",r),("V",r),("W",r),("C",h)]:
            assert len(a.get(key,[]))==cnt and all(type(x)==int for x in a.get(key,[]))
        assert len(a.get("H",[]))==r and all(len(row)==r and all(type(x)==int for x in row)
                                              for row in a.get("H",[]))
        assert all(abs(x)<=S and (100*abs(x)>42*S)==(i<h)
                   for i,x in enumerate(a.get("lambda",[])))
        if r:
            for key in ["H_e","M_e","V_e","W_e"]+(["C_e","dual","z","proj"] if h else []):
                assert type(a[key])==int and a[key]>=0
        blocks[(s,e)]=(a,eta,delta,q)
    print("37 D988 blocks; max compression bound",fixed(qmax),"max polar leakage",fixed(dmax))
    return blocks,dmax

def combined_words(a):
    # For x_i = lambda_i and W_ij = H_ij^2, define
    # c_i(k) = x_i c_i(k-1) + sum_j W_ij x_j^k.
    # This sums every ordered separation without divided differences.
    # Integer c scaled by G*S^2. At most one floor per addend x_j^k
    # plus one per row to apply x_i. |x_i|<=1.
    x=a.get("lambda",[])
    r=len(x)
    W=[[u*u for u in row] for row in a.get("H",[])]
    w2=sum(map(sum,W))
    weights=[0]*r
    result={}
    rawpowers=[1]*r
    selected={n-4 for n in INTERMEDIATE}
    for k in range(max(selected)+1):
        p=[(z*G)>>(62*k) for z in rawpowers]
        for i,row in enumerate(W):
            weights[i]=(weights[i]*x[i]//S + sum(v*w for v,w in zip(row,p)))
        if k in selected:
            n=k+4
            den=S**n
            z=u=v=0
            for i,l in enumerate(x):
                base=rawpowers[i]*l
                z+=base*l**3
                u+=base*l*S*a["H"][i][i]
                v+=base*S*(l*a["V"][i]+S*a["W"][i])
                if i<a["h"]: v+=2*base*S*S*a["C"][i]
            words=Q(sum(weights),G*S**2)
            radius=Q((k+1)*(w2+r),G*S**2)
            result[n]=[Q(z,den),n*Q(u,den),n*(Q(v,den)+words),n*radius]
        rawpowers=[u*v for u,v in zip(rawpowers,x)]
    return result,w2

def middle_moments(blocks,dmax):
    # The elementary physical operator estimate.  No fitted insertion norms.
    L=1+dmax
    b=ceil((4+K)*L**2)
    v=ceil((4+K)**2*L**2)
    w=ceil(2*(4+K)**2*L**3)
    print("D988 physical insertion norm caps",*[fixed(x,12) for x in (b,v,w)])
    sums={n:[[0,0] for _ in range(3)] for n in INTERMEDIATE}
    for (s,e),(a,eta,delta,q) in blocks.items():
        scale=2*s+1
        raw,hw=combined_words(a)
        x=a.get("lambda",[])
        h=a["h"]
        f=Q(a["tt"],S)**2
        rho=max([q]+[Q(abs(y),S) for y in x])
        cut=Q(".42")
        def val(key):
            return Q(a.get(key,0),S)
        def err(key,norm):
            return ceil(val(key+"_e")+eta*(2+eta)*norm)
        eH,eM,eV,eW=err("H",b),err("M",b*b),err("V",v),err("W",w)
        m2=[min(b*b,Q(m,S)+eM) for m in a.get("M",[])]
        assert all(t>=0 for t in m2)
        zeta=ceil(val("proj")/sqrtdown(1-val("gram")))
        dual=val("dual")+delta*zeta+b*eta
        inverse_cost=ceil(dual**2/(cut-q) + 2*b*(eta*val("z")+sqrtup(h)*zeta)
                          +2*(1+L)*zeta*val("z"))
        measure_cost=eH*(2*sqrtup(Q(hw,S**2))+eH)
        # Two retained-complement orientations, using individual row
        # norm bounds M_i instead of a worst-case uniform b^2.
        weak=sum(m2[h:],Q(0))
        strong=sum(m2[:h],Q(0))
        def trace_power(t):
            return sqrtup(Q(sum(y**(2*t) for y in x),S**(2*t))+f*q**(2*t-2))
        def nonlinear(t):
            # Binomial remainder sum for at least two errors by ratio comparison.
            assert t*delta<Q(1,2)
            return comb(t,2)*delta**2/(1-t*delta/3)
        def single(t,op,rad):
            return op*(t*delta*trace_power(t-1)+nonlinear(t)+f*q**(t-2))+rad*trace_power(t)
        for n in INTERMEDIATE:
            k=n-4
            heaviest=(k+1)//3
            assert 3*heaviest>=k-1
            a2=sum(y**(2*heaviest)*m for y,m in zip(x,m2))/Q(S**(2*heaviest))
            pair=sqrtup(a2+f*b*b*q**(2*heaviest-2))
            first=k*delta*b*pair
            leaked=(k+1)*(first+b*b*(nonlinear(k)+f*q**(k-2))+rho**k*measure_cost)
            mixed=2*((weak*(cut**(k+1)-q**(k+1))+strong*q**(k+1))/(cut-q)
                     +rho**(k+1)*inverse_cost+trace_power(k+1)*val("C_e"))
            errors=[single(n,1,0), n*single(n-2,b,eH),
                    n*(single(n-2,v,eV)+single(n-3,w,eW)+leaked+mixed)+raw[n][3]]
            for i,rad in enumerate(errors):
                assert rad>=0
                center=raw[n][i]
                sums[n][i][0]+=scale*floor(center-rad)
                sums[n][i][1]+=scale*ceil(center+rad)
    return sums

def run():
    clock=time.perf_counter()
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--round",type=Path,required=True,help="December 12 round 2236626c")
    for opt in ("short","compare-short","middle","blocks","responses","output"):
        ap.add_argument("--"+opt,type=Path)
    ap.add_argument("--only-middle",action="store_true",help="partial test, no long claim")
    ap.add_argument("--tight",action="store_true",help="use actual per-block Schur constants and Poisson cross bounds")
    opts=ap.parse_args()
    base=opts.round
    rec={}
    short=short_terms(read(opts.short or HERE/"short.json","short"))
    if opts.compare_short:
        ct=overlap(short,short_terms(read(opts.compare_short,"reference_short")))
        print(ct,"direct and generated short moment intervals overlap")
    print("   N    floor(-1e12 times incoming/outgoing upper)   target x_N")
    seed=K-Q("4.795")
    for n,h in EARLY.items():
        seed=transition(n,seed,Q(-h,10**6),short[n],rec)
    obj=read(base/"checks/b988.json")
    assert INPUTS["b988.json"]=="a952ac19db2f40c2b0ed5a11bdb2317a8f8b6cbf5cb170d42828f478b4035a9a"
    mults=[obj["d"][str(i)] for i in range(10)]
    mid=opts.middle or base/"results/relay194/workers/relay2/records"
    loaded,dmax=load_middle(mid,mults)
    vals=middle_moments(loaded,dmax)
    for n,h in INTERMEDIATE.items():
        seed=transition(n,seed,Q(-h,10**6),vals[n],rec)
    assert len(rec)==31 and seed==Q("-0.000037")
    print("PASS 62 signs through 164, last density",seed)
    out={"inputs":INPUTS,"tests":rec}
    if not opts.only_middle:
        from long_bounds import estimate
        default=base/"results/primary/workers/energy"
        values,audit=estimate(read(base/"workers/energy/frozen_heads.json"),
                              read(opts.blocks or default/"integer_blocks.json","blocks"),
                              read(opts.responses or default/"integer4.json","responses"),
                              opts.tight)
        out["long_audit"]=audit
        seed=transition(224,seed,Q("-0.00132"),values[224],rec,shift=K0)
        seed=transition(312,seed,Q("-0.000261"),values[312],rec,shift=K0,t=Q(".0612"))
        assert 312*seed==Q("-0.000261")
        print("PASS all 66 signs. x224 > -0.00132, x312 > -0.000261")
    if opts.output: opts.output.write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("elapsed seconds",round(time.perf_counter()-clock,3))

if __name__=="__main__":
    run()
