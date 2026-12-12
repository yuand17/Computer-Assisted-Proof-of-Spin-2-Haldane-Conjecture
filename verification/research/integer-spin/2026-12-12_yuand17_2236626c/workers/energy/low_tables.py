"""Exact snapshots of all degree-one to four MPO tables used in the sixth-order checks."""
import sys,json
from hashlib import sha256
from types import SimpleNamespace
from core import HERE,clean
from split6 import pack,unpack

TABLE4_SHA="c83c73a8b8c3b894e06caa7e6f881cd7006f2c3df2408624d387cd27af6e71b2"
FILE=HERE/"frozen_tables4.json"

def as_bytes(obj):
    z={f"pair{l}{k}":pack(a) for (l,k),a in obj.tiles.items()}
    for (l,k,adj),(side,c) in obj.actions.items():
        q=(side,[]) if adj else ([],side)
        z[("left" if adj else "right")+f"{l}{k}"]=pack((*q,{(0,0):c}))
    assert len(z)==22
    return json.dumps(clean(z),sort_keys=True,separators=(",",":")).encode("ascii")

def tables():
    raw=FILE.read_bytes()
    assert sha256(raw).hexdigest()==TABLE4_SHA
    z={name:unpack(v) for name,v in json.loads(raw).items()}
    assert len(z)==22
    return z

def load_low(obj,mag):
    from wide6 import Wide
    obj.mag=mag
    obj.engine=Wide(mag,True)
    obj.tiles={};obj.actions={}
    for name,(a,b,g) in tables().items():
        l,k=map(int,name[-2:])
        if name.startswith("pair"):
            assert len(a)+len(b)==l+1
            obj.tiles[l,k]=(a,b,g)
        else:
            adj=name.startswith("left")
            assert adj or name.startswith("right")
            assert (not b if adj else not a) and len(a)+len(b)==l+1
            assert set(g)=={(0,0)} and abs(g[0,0])<1000
            obj.actions[l,k,adj]=(a if adj else b,g[0,0])
    assert len(obj.tiles)==10 and len(obj.actions)==12
    assert as_bytes(obj)==FILE.read_bytes()

if __name__=="__main__":
    from measure6 import Low
    import psutil
    print("free",psutil.virtual_memory().available,"cpu",psutil.cpu_percent(.2))
    assert psutil.virtual_memory().available>5*2**30
    dummy=SimpleNamespace(A={})
    obj=Low(dummy)
    raw=as_bytes(obj)
    if "--record" in sys.argv:
        assert not FILE.exists()
        FILE.write_bytes(raw)
    assert raw==FILE.read_bytes()
    print(len(raw),sha256(raw).hexdigest())
    if TABLE4_SHA!="TBD":load_low(obj,dummy)
