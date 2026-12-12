"""Uniform order-two responses for the fresh integer fourth-order certificate.

All 38 exterior roots use the same residual and pairing calculation through
degree two. The largest 13 also use signed pairings through degree four.
An archived vector proposal skips all solves. There is no fifth- or
sixth-order physical table input on this route.
"""
from fractions import Fraction as F
from hashlib import sha256
import argparse,json,time,gc,psutil
from core import HERE,SHA,GAUGE_SHA,LEGS_SHA,Tensor,Sector,jwrite,clean
from header6 import header,HEAD_SHA
from low_initial import low as initial_low,LOW_SHA
from low_tables import TABLE4_SHA
from measure6 import get_base,Low,proposals
from proposal6 import LoggedMagnetic
from wide6 import guard,Wide

KEYS=dict(sha=SHA,heads=HEAD_SHA,legs=LEGS_SHA,gauge=GAUGE_SHA,low=LOW_SHA,tables=TABLE4_SHA)

def run():
    parser=argparse.ArgumentParser()
    parser.add_argument("labels",nargs="*")
    parser.add_argument("--band",choices=("signed","short","all"))
    parser.add_argument("--seconds",type=int,default=7200)
    parser.add_argument("--output",default="integer4.json")
    parser.add_argument("--record",action="store_true")
    parser.add_argument("--archive",action="store_true")
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--compare",action="store_true")
    parser.add_argument("--require-frozen",action="store_true")
    parser.add_argument("--base-only",action="store_true")
    args=parser.parse_args()
    assert 0<args.seconds<=10800
    assert not (args.record and args.compare)
    assert bool(args.labels)!=bool(args.band)
    if args.base_only:
        assert args.record and args.archive and len(args.labels)==1
    guard(args.seconds,768*2**20 if args.base_only else 3*2**30)
    out=HERE/args.output
    assert out.resolve().parent==HERE
    rec={}
    if out.exists() and (args.record or args.compare):
        assert args.resume or args.compare
        rec=json.loads(out.read_bytes())
    p=header();prior={**p["nominal"],**initial_low()}
    loc=p["locations"]
    assert set(prior)==set(loc)
    def signed(label):return abs(loc[label]["center"])>F(".915")
    labels=args.labels or sorted((a for a in loc if args.band=="all" or signed(a)==(args.band=="signed")),
                                key=lambda a:-abs(loc[a]["center"]))
    assert labels and len(labels)==len(set(labels))
    if args.band:assert len(labels)==dict(all=38,signed=13,short=25)[args.band]
    t=Tensor();mag=LoggedMagnetic(t);low=Low(mag,frozen=True)
    assert max(t.norms)<F(3,2)
    cache={};engine=Wide(mag,True)
    for label in labels:
        old=rec.get(label)
        if old:
            assert all(old[key]==value for key,value in KEYS.items())
            if old["complete"] and args.resume and not args.compare:
                print("already complete",label,flush=True)
                continue
        if args.compare:assert old and old["complete"]
        gc.collect()
        assert psutil.virtual_memory().available>5*2**30
        start=time.monotonic()
        def tick(msg):
            print(label,msg,"seconds",round(time.monotonic()-start,3),
                  "peak",int(psutil.Process().memory_info().peak_wset),flush=True)
        s,e,i=map(int,label.split(":"))
        sec=Sector(t,s,e)
        mag.start(sec,label,2)
        if args.require_frozen:assert mag.replay
        if not mag.replay and (s,e) not in cache:cache[s,e]=proposals(sec)
        v,L,R=get_base(sec,mag,low,cache.get((s,e)),loc[label],prior[label],2,tick)
        tag=sha256(json.dumps(clean(v),sort_keys=True).encode()).hexdigest()
        digest=mag.finish(tag,args.archive)
        tick(f"base {tag} columns {digest} replay {mag.replay}")
        if old:
            assert old["base"]==tag and old["coordinates"]==digest
            assert old["signed"]==signed(label)
            if not args.compare:v["pairs"].update(old["values"]["pairs"])
        def save(done):
            if not args.record:return
            rec[label]=dict(**KEYS,base=tag,coordinates=digest,signed=signed(label),values=v,
                           complete=done,peak=int(psutil.Process().memory_info().peak_wset),
                           elapsed=round(time.monotonic()-start,3))
            tmp=out.with_suffix(".partial")
            jwrite(tmp,rec)
            tmp.replace(out)
        save(False)
        if args.base_only:
            tick("BASE ONLY")
            return
        if signed(label):
            for k in range(1,5):
                for l in range(1,k+1):
                    need=[(a,b) for a in range(3) for b in range(3)
                          if a+b+k<=4 and f"{a}{b}:{l}{k}" not in v["pairs"]]
                    if not need:continue
                    assert psutil.virtual_memory().available>5*2**30
                    q=engine.pair(low.tiles[l,k],L,R,need)
                    for (i,j),x in q.items():v["pairs"][f"{i}{j}:{l}{k}"]=x
                    save(False)
                    tick(f"tile {l}{k} pairs {len(q)}")
                    gc.collect()
        del L,R
        if args.compare:
            assert clean(v)==old["values"]
            tick("MATCH")
        else:
            save(True);tick("COMPLETE")
if __name__=="__main__":run()
