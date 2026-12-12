"""Optional proposal reconstruction for the 19 lowest isolated heads.

The exact integer residual pass measures these numbers as proposals and
needs no correctness or numerical accuracy from their source.
"""
import json,sys
from hashlib import sha256
from fractions import Fraction as F
from core import HERE
from header6 import header,serialized
LOW_SHA="a1425e5ab77fdac1c8e69ec7648b151fb6295c2e5305f8b59ce77ce91fc7970d"
def low():
    raw=(HERE/"frozen_low.json").read_bytes()
    assert sha256(raw).hexdigest()==LOW_SHA
    values=json.loads(raw)
    a=header()
    assert set(values)==set(a["locations"])-set(a["nominal"])
    return values
if __name__=="__main__":
    a=header()
    jets=json.loads((HERE/"total4.json").read_text())["jets"]
    z={name:[[u,"0"] for u,e in v[:3]] for name,v in jets.items() if name not in a["nominal"]}
    raw=serialized(z);p=HERE/"frozen_low.json"
    if "--record" in sys.argv:
        assert not p.exists()
        p.write_bytes(raw)
    print(len(raw),sha256(raw).hexdigest())
    assert raw==p.read_bytes()
    if LOW_SHA!="TBD":low()
