"""Fresh D1573 all-ring energy certificate, using binary forms and Casimir.

Usage: python -B workers/review/stationary_recheck.py
Optional --pilot tests geometry and times two channel iterations, without
making any assertion about the full energy endpoint. No files are changed.
"""
from collections import Counter
from functools import cache
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb, gcd, perm
from pathlib import Path
from time import perf_counter
import sys
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
SOURCE=(Path(__file__).resolve().parents[3]/"2026-12-10_yuand17_10de5579"/
        "workers"/"field26"/"energy"/"trial_further.json")
HASH="e432b20167c44f83d088d93ac1e130a4b10c662466cfe6de411f443cfd873be4"
TARGET=Fraction(-476124821542906,10**14)
w=[comb(4,i) for i in range(5)]

def read_tensor():
    data=SOURCE.read_bytes()
    assert sha256(data).hexdigest()==HASH
    model=json.loads(data)
    s=model["virtual_spins"]
    assert s==sorted(s)
    dims=dict(Counter(s))
    assert sum((2*j+1)*d for j,d in dims.items())==1573
    digits=iter(int(v) for v in model["integer_parameters"])
    mats={}
    for j,d in dims.items():
        targets=[k for k in dims if abs(j-k)<=2<=j+k]
        rows=np.array([[next(digits) for k in targets for _ in range(dims[k])]
                       for _ in range(d)],dtype=object)
        offset=0
        for k in targets:
            mats[j,k]=rows[:,offset:offset+dims[k]].copy()
            offset+=dims[k]
    assert next(digits,None) is None
    return dims,mats

@cache
def form(j,k):
    """Primitive transvectant of monomials of degrees four and 2k."""
    t=2+k-j
    assert 0<=t<=min(2*k,4)
    c={}
    for a,b in product(range(5),range(2*k+1)):
        r=a+b-t
        p=sum((-1)**v*comb(t,v)*perm(a,t-v)*perm(4-a,v)
              *perm(b,v)*perm(2*k-b,t-v) for v in range(t+1))
        if p:
            assert 0<=r<=2*j
            c[a,b]=p
    g=gcd(*c.values())
    assert g>0
    return {u:v//g for u,v in c.items()}

def one(j,k):
    y=[0]*(2*j+1)
    for (a,b),u in form(j,k).items():
        y[a+b-2-k+j]+=w[a]*comb(2*k,b)*u*u
    assert y[0]>0 and all(v==y[0]*comb(2*j,r) for r,v in enumerate(y))
    return y[0]

def double(j,l,mids,r):
    """Two-site energy angular matrix using S_tot^- S_tot^+."""
    z=np.zeros((len(mids),len(mids)),dtype=object)
    for c in range(2*l+1):
        t=r-j-c+l
        if abs(t)>4:
            continue
        cols={}
        zero=np.zeros(len(mids),dtype=object)
        for a in range(5):
            b=t+4-a
            if 0<=b<=4:
                cols[a,b]=np.array([
                   form(j,k).get((a,b+c-2-l+k),0)*form(k,l).get((b,c),0)
                   for k in mids],dtype=object)
        for a,b in product(range(5),repeat=2):
            if a+b==4+t:
                v=cols[a,b]
                z+=comb(2*l,c)*w[a]*w[b]*(t*(t+1)-12)*np.outer(v,v)
            elif a+b==5+t:
                v=a*cols.get((a-1,b),zero)+b*cols.get((a,b-1),zero)
                z+=comb(2*l,c)*w[a]*w[b]*np.outer(v,v)
    assert all(v%(2*comb(2*j,r))==0 for v in z.flat)
    return z//(2*comb(2*j,r))

def angular(dims,mats):
    C={(j,k):one(j,k) for j,k in mats}
    A={}
    for j,l in product(dims,repeat=2):
        ks=[k for k in dims if (j,k) in mats and (k,l) in mats]
        if ks:
            g=double(j,l,ks,2*j)
            for r in range(2*j):
                assert np.array_equal(double(j,l,ks,r),g)
            A[j,l]=ks,g
    return C,A

def matmul(x,y):
    assert x.dtype==y.dtype==object
    return x@y

def step(mats,C,dims,R,L):
    Fr={j:np.zeros((d,d),dtype=object) for j,d in dims.items()}
    Fl={j:np.zeros((d,d),dtype=object) for j,d in dims.items()}
    for (j,k),m in mats.items():
        Fr[j]+=C[j,k]*matmul(matmul(m,R[k]),m.T)
        Fl[k]+=C[j,k]*matmul(matmul(m.T,L[j]),m)
    return Fr,Fl

def norm(X):
    return sum(np.trace(x) for x in X.values())
def center(X):
    # Normalize to total reduced trace. This step only proposes witnesses.
    n=norm(X)
    assert n>0
    return {j:((v<<192)+n//2)//n for j,v in X.items()}

def psd(X):
    """Strict positivity by positive multiples of Schur complements."""
    assert np.array_equal(X,X.T)
    A=X.copy()
    while len(A):
        if A[0,0]<=0:
            return False
        if len(A)==1:
            break
        H=A[0,0]*A[1:,1:]-np.outer(A[1:,0],A[1:,0])
        h=gcd(*H.flat)
        if h==0:
            return False
        A=H//h
    return True

def pair(A,B):
    return sum(sum((A[j].T*B[j]).flat) for j in A)
def energy(mats,A,L,R):
    total=0
    for (j,l),(ks,G) in A.items():
        X=[matmul(mats[j,k],mats[k,l]) for k in ks]
        Y=[matmul(matmul(L[j],x),R[l]) for x in X]
        for i,x in enumerate(X):
            for h,y in enumerate(Y):
                total+=G[i,h]*sum((x*y).flat)
    return total

def main():
    pilot='--pilot' in sys.argv
    t=perf_counter()
    dims,mats=read_tensor()
    C,A=angular(dims,mats)
    print("checked angular blocks",len(C),len(A),"seconds",round(perf_counter()-t,3),flush=True)
    R=L={j:np.eye(d,dtype=object)<<192 for j,d in dims.items()}
    for i in range(1,801):
        Fr,Fl=step(mats,C,dims,R,L)
        if pilot and i==3:
            print("pilot only",pair(Fr,L)==pair(R,Fl),
                  "seconds",round(perf_counter()-t,3),flush=True)
            return
        if i%100==0:
            print("step",i,"seconds",round(perf_counter()-t,3),flush=True)
        if i in (451,551,651,751,800):
            assert pair(Fr,L)==pair(R,Fl)
            assert all(psd(v) for v in [*R.values(),*L.values()])
            M=pair(L,R)
            assert M>0
            J=pair(L,Fr)
            # An exact positive integer above a trial Rayleigh value.
            s=-(-(J*((1<<54)+1))//(M<<54))
            assert s>0
            if all(psd(s*R[j]-Fr[j]) and psd(s*L[j]-Fl[j]) for j in dims):
                E=energy(mats,A,L,R)
                Q=Fraction(E,s*s*M)
                assert Q<=TARGET
                print("iterations",i-1,"scale",s,flush=True)
                print("matrix pairing",M,flush=True)
                print("exchange numerator",E,flush=True)
                print("energy upper 1e-18",-(-Q*10**18//1),flush=True)
                print("target verified",TARGET,"seconds",round(perf_counter()-t,3),flush=True)
                return
        R,L=center(Fr),center(Fl)
    raise ArithmeticError("No certified stationary pair")

if __name__=="__main__":
    main()
