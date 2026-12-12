"""Reproducible ordinary-center proposals. Acceptance is by integer residuals and circles."""
from fractions import Fraction as F
from hashlib import sha256
import json,sys
from core import HERE,SHA,clean
from contours import EPS,Q,resolvent
from interior6 import R

def archive_proposals():
    # Once-only construction from the exploratory spectra. Values may be
    # proposed by any other method. This function has no acceptance role.
    from rough4 import all_locations
    loc=all_locations()
    old=json.loads((HERE/"blocks.json").read_text())["blocks"]
    jets=json.loads((HERE/"total4.json").read_text())["jets"]
    centers={s:b.get("centers",[]) for s,b in old.items()}
    nom={k:[[x,"0"] for x,e in v[:4]] for k,v in jets.items() if abs(F(loc[k]["center"]))>F(".895")}
    return clean(dict(sha=SHA,centers=centers,locations=loc,nominal=nom))

def serialized(v):
    return json.dumps(v,sort_keys=True,separators=(",",":")).encode("ascii")

HEAD_SHA="1ebe3d4fc99581722471bc61e6b099925a05356225989db89c69806074039dd8"
def header():
    raw=(HERE/"frozen_heads.json").read_bytes()
    assert sha256(raw).hexdigest()==HEAD_SHA
    p=json.loads(raw);assert p["sha"]==SHA
    loc=p["locations"];centers=p["centers"]
    assert set(centers)=={f"{s}:{v}" for s in range(21) for v in (-1,1)}
    seen=set()
    for name,row in centers.items():
        a=list(map(F,row))
        assert len(a)<=16 and all(abs(x)<F("1.001") for x in a)
        if not a:continue
        r=F(R[name],10**5)
        assert r>Q and EPS*resolvent(r,min(abs(r-abs(x)) for x in a))<1
        for i,x in enumerate(a):
            if abs(x)<r:continue
            label=f"{name}:{i}";seen.add(label)
            v=loc[label]
            assert F(v["center"])==x and i==v["index"]
            s=F(v["radius"])
            assert s>0 and abs(x)-s>Q
            assert all(abs(x-y)>=2*s for j,y in enumerate(a) if j!=i)
            g=resolvent(abs(x)-s,s)
            assert EPS*g<1 and F(v["M"])>=g/(1-EPS*g)
            for t in ("center","radius"):v[t]=F(v[t])
    assert seen==set(loc) and len(loc)==38
    assert {k for k,v in loc.items() if abs(v["center"])>F(".895")}==set(p["nominal"])
    return p

if __name__=="__main__":
    v=archive_proposals();x=serialized(v);name=HERE/"frozen_heads.json"
    if "--record" in sys.argv:
        assert not name.exists()
        name.write_bytes(x)
    assert name.read_bytes()==x
    print(len(x),sha256(x).hexdigest())
    if HEAD_SHA!="TBD":header()
