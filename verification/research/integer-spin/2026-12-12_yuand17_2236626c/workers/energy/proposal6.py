"""Archive exact dyadic proposals on the 2^-110 grid.

No quality of these vectors is assumed. A replay can bypass all eigenvector
and GMRES solves. Low-order pairings and residuals must still be remeasured.
"""
import os,json
from pathlib import Path
import numpy as np
from hashlib import sha256
from magnetic import Magnetic
from core import HERE,iquant,LEGS_SHA
from header6 import HEAD_SHA

SCRATCH=HERE.parents[1]/"scratch"/"energy"
def check_scratch():
    assert SCRATCH.resolve()==HERE.resolve().parents[1]/"scratch"/"energy"

def response_path(label,p=3):
    assert p in (2,3)
    s,sign,index=map(int,label.split(":"))
    assert 0<=s<=20 and sign in (-1,1) and 0<=index<16
    return SCRATCH/f"response_p{p}_{s}_{sign}_{index}.npz"

def ordinary_path(s,e):
    assert 0<=s<=20 and e in (-1,1)
    return SCRATCH/f"ordinary_s{s}_e{e}.npz"

def encode(raw):
    # Use two signed 64-bit words, taking the low word nonnegative.
    lo=(raw%(1<<63)).astype("<i8")
    hi=(raw//(1<<63)).astype("<i8")
    z=np.stack((lo,hi))
    b=decode(z)
    assert np.array_equal(b,raw)
    return z

def decode(z):
    assert z.ndim==3 and len(z)==2 and z.dtype==np.dtype("<i8")
    assert z[0].min()>=0
    return z[0].astype(object)+z[1].astype(object)*(1<<63)

def validate(z,n,p):
    assert z.shape==(2,8+2*p,n) and p in (2,3)
    raw=decode(z)
    assert all(type(x)==int and abs(x)<=1000*2**110 for x in raw.flat)
    return raw

def get_archive(path,label):
    with np.load(path,allow_pickle=False) as a:
        assert str(a["label"])==label and str(a["legs"])==LEGS_SHA and str(a["heads"])==HEAD_SHA
        return a["coords"].copy(),str(a["base"])

class LoggedMagnetic(Magnetic):
    def start(self,sec,label,p):
        check_scratch()
        self.path=response_path(label,p)
        self.label=label
        self.replay=self.path.is_file()
        self.p=p;self.size=sec.shape[0];self.cursor=0
        if self.replay:
            z,self.expected=get_archive(self.path,label)
            self.raw=validate(z,self.size,p)
        else:self.raw=[]

    def embed(self,sec,v):
        if self.replay:
            assert v is None
            raw=self.raw[self.cursor]
        else:
            assert v.shape==(self.size,) and np.max(np.abs(v))<1000
            raw=iquant(v,2**110)
            self.raw.append(raw)
        self.cursor+=1
        return self.embed_grid(sec,raw)

    def finish(self,base,archive):
        assert self.cursor==8+2*self.p
        if self.replay:assert base==self.expected
        z=encode(np.array(self.raw,dtype=object))
        validate(z,self.size,self.p)
        if archive and not self.replay:
            assert self.path.parent==SCRATCH and not self.path.exists()
            SCRATCH.mkdir(parents=True,exist_ok=True)
            tmp=self.path.with_suffix(".partial.npz")
            np.savez_compressed(tmp,coords=z,label=self.label,legs=LEGS_SHA,heads=HEAD_SHA,base=base)
            tmp.replace(self.path)
        if self.replay or archive:
            other,f=get_archive(self.path,self.label)
            assert f==base and np.array_equal(z,other)
        self.raw=[]
        return sha256(z.tobytes()).hexdigest()
