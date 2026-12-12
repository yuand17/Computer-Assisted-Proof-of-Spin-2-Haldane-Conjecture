"""Short-range real matrix enclosures in original dyadic units.

Represent a center by five signed/unsigned base-2^22 digits, with a
Frobenius error in units 2^-88. All bulk arithmetic is signed int64.
"""
import numpy as np
from math import isqrt
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("enable assertions")

R=2**22
U=R**4
NMAX=256
def ceildiv(a,b):return -(-a//b)
def upper(x):return isqrt(x-1)+1 if x else 0
def exact(x):
    x=Q(x)*U
    assert x.denominator==1
    return x.numerator
def radical(x):
    y=Q(x)*U**2
    d=isqrt(abs(y.numerator)//y.denominator)
    return -d if x<0 else d

class Box:
    def __init__(self,d,e):
        assert d.dtype==np.int64 and d.ndim==3 and d.shape[0]==5 and 0<max(d.shape[1:])<=NMAX
        assert -R<=d[0].min()<=d[0].max()<=R
        self.d=d
        assert type(e)==int and e>=0
        self.e=e
        a=abs(d[0]*R+d[1])+1
        self.linf=int(a.max())*(U//R)
        shift=max(0,int(a.max()).bit_length()-22)
        v=-((-a)>>shift)
        assert int(v.max())<=2**22
        self.norm=(upper(int(np.sum(v*v)))<<shift)*(U//R)

    @classmethod
    def start(cls,a,e=0):
        x=np.array(a,dtype=object)
        assert all(type(t)==int for t in x.flat)
        d=np.empty((5,*x.shape),dtype=np.int64)
        for i in (4,3,2,1):
            d[i]=x%R
            x=x//R
        d[0]=x
        return cls(d,e)
    @classmethod
    def carry(cls,d,e):
        for k in range(d.shape[0]-1,0,-1):
            d[k-1]+=d[k]>>22
            if k<=4:d[k]&=R-1
        return cls(d[:5].copy(),e)

    @property
    def T(self):
        a=object.__new__(Box)
        a.d=self.d.transpose(0,2,1)
        a.e=self.e;a.norm=self.norm;a.linf=self.linf
        return a
    def __add__(self,b):
        assert self.d.shape==b.d.shape
        return Box.carry(self.d+b.d,self.e+b.e)
    def __sub__(self,b):
        assert self.d.shape==b.d.shape
        return Box.carry(self.d-b.d,self.e+b.e)
    def scale(self,k):
        k=Q(k)
        if k.denominator==1:
            h=int(k)
            assert abs(h)<=2**20
            return Box.carry(h*self.d,self.e*abs(h))
        v=k*U
        return self.product(Box.start([[v.numerator//v.denominator]],int(v.denominator!=1)),False)
    def __matmul__(self,b):return self.product(b,True)
    def err(self,b,linf=False):
        return ceildiv(self.e*(b.linf if linf else b.norm)+b.e*(self.norm+self.e),U)
    def product(self,b,dense):
        if dense:
            assert self.d.shape[2]==b.d.shape[1]
            shp=(self.d.shape[1],b.d.shape[2])
            c=np.ascontiguousarray(b.d.transpose(0,2,1))
            y=np.zeros((9,*shp),dtype=np.int64)
            for i in range(5):
                for j in range(5):
                    y[i+j]+=np.einsum('ik,jk->ij',self.d[i],c[j])
        else:
            assert self.d.shape==b.d.shape or b.d.shape[1:]==(1,1)
            shp=self.d.shape[1:]
            y=np.zeros((9,*shp),dtype=np.int64)
            for i in range(5):
                for j in range(5):y[i+j]+=self.d[i]*b.d[j]
        return Box.carry(y,self.err(b)+upper(shp[0]*shp[1]))
    def left(self,pack):
        r,c,b,m=pack
        src=self.d[:,c,:]
        y=np.zeros((9,m,self.d.shape[2]),np.int64)
        for i in range(5):
            for j in range(5):y[i+j,r]+=src[i]*b.d[j]
        return Box.carry(y,self.err(b,True)+upper(len(r)*self.d.shape[2]))
    def dot(self,b):
        assert self.d.shape==b.d.shape
        m=sum(int(np.einsum('ij,ij->',u,v))*(R**(8-i-j))
              for i,u in enumerate(self.d) for j,v in enumerate(b.d))
        # The numerator is exact and in units U^-2.
        e=self.e*b.norm+b.e*self.norm+self.e*b.e
        return m-e,m+e
    def trace(self):
        q=self.d.shape[1]
        assert self.d.shape[2]==q
        m=sum(int(np.trace(v))*(R**(4-i)) for i,v in enumerate(self.d))
        e=self.e*upper(q)
        return (m-e)*U,(m+e)*U
