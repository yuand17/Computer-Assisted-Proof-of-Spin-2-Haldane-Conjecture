"""Frobenius balls with exact integer dense products.

Z=2^80 quantizes the central entries. Errors are integers in the same units.
Five base-2^20 digits per entry suffice under the checked matrix-size limits.
All dense products, carries and norm bounds use signed int64 integers.
"""
import numpy as np
from math import isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Enable assertions")
B=2**20;L=5;Z=B**(L-1)
LIMIT=260

def ceildiv(x,y):return -((-x)//y)
def size(a):return 1+isqrt(a.size-1)

def from_int(x):
    a=np.asarray(x,dtype=object)
    out=[]
    for _ in range(L-1):
        out.append(np.asarray(a%B,dtype=np.int64));a=a//B
    assert np.max(abs(a))<=B
    out.append(np.asarray(a,dtype=np.int64))
    return tuple(reversed(out))

def normalize(v):
    # v[0] multiplies B^0. v[k] multiplies B^(-k).
    carry=0
    for i in range(len(v)-1,0,-1):
        a=v[i]+carry
        carry=a//B
        v[i]=a-B*carry
    return tuple([v[0]+carry]+v[1:L])

def radius(x):
    # Upper Frobenius norm, units 1/B. All v are nonnegative uint-sized.
    w=np.abs(x[0]*B+x[1]).astype(np.int64)+1
    shift=1<<max(0,int(np.max(w)).bit_length()-22)
    v=(w+shift-1)//shift
    assert int(np.max(v))<=2**22
    return shift*(isqrt(int(np.sum(v*v)))+1)

def to_int(x):
    assert all(np.size(y)==1 for y in x)
    r=0
    for y in x:r=r*B+int(np.asarray(y).item())
    return r

class Ball:
    def __init__(self,digits,err,norm=None):
        self.d=digits
        self.e=int(err)
        q=digits[0]
        assert len(digits)==L and all(x.dtype==np.int64 for x in digits)
        assert q.ndim<=2 and max(q.shape,default=1)<=LIMIT and q.size>0
        assert abs(q).max()<=B
        self.n=radius(digits) if norm is None else norm
    @staticmethod
    def raw(x,error=0):
        return Ball(from_int(x),error)
    @staticmethod
    def integer(n):
        return Ball.raw(int(n)*Z)
    @property
    def T(self):
        return Ball(tuple(x.T for x in self.d),self.e,self.n)
    def __add__(self,other):
        assert self.d[0].shape==other.d[0].shape
        return Ball(normalize([x+y for x,y in zip(self.d,other.d)]),self.e+other.e)
    def __sub__(self,other):
        assert self.d[0].shape==other.d[0].shape
        return Ball(normalize([x-y for x,y in zip(self.d,other.d)]),self.e+other.e)
    def mul(self,other,mode):
        e=ceildiv((self.n*other.e+other.n*self.e)*(Z//B)+self.e*other.e,Z)
        out=[0]*(2*L-1)
        a=self.d[0];b=other.d[0]
        if mode=="dot":
            assert a.shape==b.shape
            # Sum each product after normalizing per entry, then normalize again.
            c=self.mul(other,"point")
            return Ball(normalize([np.sum(z) for z in c.d]),e+a.size)
        if mode=="point":
            assert a.shape==b.shape or a.size==1 or b.size==1
        else:assert mode=="mat" and a.ndim==b.ndim==2 and a.shape[1]==b.shape[0]
        for i,u in enumerate(self.d):
            for j,v in enumerate(other.d):
                out[i+j]+=np.einsum('ij,kj->ik',u,np.ascontiguousarray(v.T)) if mode=="mat" else u*v
        return Ball(normalize(out),e+size(out[0]))
    def __matmul__(self,other):return self.mul(other,"mat")
    def __mul__(self,other):
        if isinstance(other,int):
            assert abs(other)<2**18
            return Ball(normalize([x*other for x in self.d]),self.e*abs(other))
        return self.mul(other,"point")
    def dot(self,other):return self.mul(other,"dot")
    def interval(self):
        y=to_int(self.d)
        return F(y-self.e,Z),F(y+self.e,Z)
    def diag(self,indices,weights,shape):
        # A weighted partial row permutation on the left. Indices (r,c)
        # select entries W[r,c]. Distinct r and c are checked by the caller.
        r,c=indices
        assert shape[1]==len(self.d[0]) and len(r)==len(c)==len(weights.d[0])
        v=self.d[0].shape[1]
        out=[0]*(2*L-1)
        for i,x in enumerate(self.d):
            a=x[c]
            for j,y in enumerate(weights.d):out[i+j]+=a*y[:,None]
        y=normalize(out)
        def pad(x):
            a=np.zeros((shape[0],v),dtype=np.int64)
            a[r]=x
            return a
        ns=int(np.max(abs(weights.d[0]*B+weights.d[1])))+1
        e=ceildiv((self.n*weights.e+ns*self.e)*(Z//B)+self.e*weights.e,Z)
        return Ball(tuple(pad(u) for u in y),e+size(y[0]))
