"""Exact spin and scalar checks independent of every dense-mode solve."""
from core import HERE,SHA,DATA,reduced_tensor,intertwiner,coeff,WEIGHTS,F
import json,math
from hashlib import sha256
import numpy as np

def op(s):
    n=2*s+1
    lo=np.zeros((n,n),dtype=object)
    hi=lo.copy()
    for i in range(n-1):lo[i,i+1]=i+1;hi[i+1,i]=2*s-i
    return hi,lo

def check(dims,w):
    for (j,k),c in w.items():
        assert c.shape==(dims[j],dims[k])
        ej,fj=op(j);ek,fk=op(k)
        p=intertwiner(j,k)
        assert np.any(p[4])
        assert not np.any(ej@p[4]-p[4]@ek)
        for m in range(-2,3):
            x=p[m+2]
            for i,b in np.ndindex(x.shape):
                if i-j!=b-k+m:assert not x[i,b]
            dx=fj@x-x@fk
            assert not np.any(dx-((2+m)*p[m+1] if m>-2 else 0))
            dx=ej@x-x@ek
            assert not np.any(dx-((2-m)*p[m+3] if m<2 else 0))
        for i in range(2*j+1):
            ck=sum(F(WEIGHTS[m]*math.comb(2*k,b)*int(t[i,b])**2,math.comb(2*j,i))
                  for m,t in enumerate(p) for b in range(2*k+1))
            assert ck==coeff(j,k)>0
    print("irreps",len(w),"all support, ladders and scalar rows passed")
def main():
    blob=DATA.read_bytes();assert sha256(blob).hexdigest()==SHA
    data=json.loads(blob);dims,w=reduced_tensor(data)
    check(dims,w)
    # Verify every block size independently from the spin multiplicities.
    blocks=json.loads((HERE/"blocks.json").read_text())["blocks"]
    total=0
    for s in range(21):
        for parity in (-1,1):
            n=0
            for j,d in dims.items():
                for k,e in dims.items():
                    if j>k or not abs(j-k)<=s<=j+k:continue
                    n+=d*e if j!=k else d*(d+parity*(-1)**s)//2
            total+=n*(2*s+1)
            if f"{s}:{parity}" in blocks:
                assert blocks[f"{s}:{parity}"]["n"]==n
    assert total==1573**2
    print("total transfer dimension",total,"available blocks verified",len(blocks))
if __name__=="__main__":main()
