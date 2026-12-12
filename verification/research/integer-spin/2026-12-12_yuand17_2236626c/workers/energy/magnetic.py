"""Compensated, integer-limb contractions in highest magnetic weight.

All acceptance operations use base 2^20 digits with four fractional limbs.
The floating-point version of cgemm is not used. Each FP64 partial sum is
an exactly representable integer. Small tails are explicitly budgeted.
"""
from fractions import Fraction as F
import os
from functools import cache
from math import comb,isqrt
import numpy as np
from core import g,coeff,intertwiner,iquant,up,rootup,KAPPA

PURE=os.environ.get("ENERGY_PURE","0")=="1"
DI=np.int64 if PURE else np.float64
BASE=1<<20
GRID=BASE**4
DIG=5
UNIT=F(1,GRID)
# A simple uniform error per point entry after radical multiplication.
ENTRY=2*UNIT

def digits(a):
    """An array of integer multiples of 2^-80 to balanced signed digits."""
    x=np.asarray(a,dtype=object)
    y=np.empty((DIG,)+x.shape,dtype=DI)
    for i in range(DIG-1,0,-1):
        h=(x+BASE//2)//BASE
        y[i]=x-h*BASE
        x=h
    y[0]=x
    assert np.max(np.abs(y[0]),initial=0)<BASE
    return y

def centers(a):
    """Exact conversion to integer multiples of 2^-80."""
    z=np.asarray(a[0],dtype=np.int64).astype(object)
    for h in a[1:]:z=z*BASE+np.asarray(h,dtype=np.int64).astype(object)
    return z

def fl(a):
    """An uncertified double conversion for proposing solve centers."""
    return sum(a[i]*2.**(-20*i) for i in reversed(range(5)))

def carry(y):
    # limbs above band 4 are discarded. Their carries go to higher digits.
    for k in range(len(y)-1,0,-1):
        if PURE:
            assert y.dtype==np.int64
            h=y[k]>>20
            r=y[k]-h*BASE
            q=h+((r>BASE//2)|((r==BASE//2)&((h&1)!=0)))
        else:q=np.rint(y[k]/BASE)
        if k<5:y[k]-=BASE*q
        y[k-1]+=q
    assert np.max(np.abs(y[0]),initial=0)<BASE
    return y[:DIG]

def mm(a,b):
    assert a.ndim==b.ndim==3 and a.shape[0]==b.shape[0]==DIG
    assert a.shape[2]==b.shape[1]<=221
    y=np.zeros((7,a.shape[1],b.shape[2]),DI)
    for i in range(DIG):
        for j in range(min(DIG,7-i)):
            y[i+j]+=a[i]@b[j]
    return carry(y)

def times(c,b):
    assert c.shape==(DIG,) and b.shape[0]==DIG
    y=np.zeros((7,)+b.shape[1:],DI)
    for i in range(DIG):
        if not c[i]:continue
        width=min(DIG,7-i)
        y[i:i+width]+=c[i]*b[:width]
    return carry(y)

def radical(x):
    x=F(x)
    assert x>=0
    return isqrt((x.numerator*GRID**2)//x.denominator)

def qscale(x):
    x=F(x)
    return digits((x*GRID).__floor__())

def combine(*terms):
    """Exact integer-limb sum over states, possibly with coalesced charges."""
    assert len(terms)<=12
    y={}
    for x in terms:
        for key,a in x.items():
            if key not in y:y[key]=a.copy()
            else:y[key]+=a
    return {p:carry(v) for p,v in y.items()}

def scale(c,x):
    f=qscale(c)
    return {p:times(f,v) for p,v in x.items()}

def dot(x,y):
    # A magnetic rectangle is at most 221 by 221. The accumulated
    # digit totals over all rectangles are computed as Python integers.
    z=np.zeros((DIG,DIG),dtype=object)
    for k,a in x.items():
        if k not in y:continue
        b=y[k]
        assert a.shape==b.shape and a.shape[1]<=221 and a.shape[2]<=221
        m=a.reshape(5,-1).astype(np.int64)
        n=b.reshape(5,-1).astype(np.int64)
        z+=(m@n.T).astype(object)
    return F(sum(int(z[i,j])*BASE**(8-i-j) for i in range(5) for j in range(5)),GRID**2)

def norm(x):
    return rootup(dot(x,x))
def norm_linear(*terms):
    """Exact rational linear combination with no digit re-rounding."""
    s=F(0)
    for i,(a,x) in enumerate(terms):
        s+=a*a*dot(x,x)
        for b,y in terms[:i]:s+=2*a*b*dot(x,y)
    return rootup(s)

@cache
def physical(word):
    # Each tuple is (input, output, exact quantized coefficient in GRID units).
    # Labels +/-1 denote S^+/- / sqrt(2). 0 denotes Sz.
    out=[]
    for m in range(-2,3):
        z=m;fq=F(1);sgn=1
        for a in reversed(word):
            if a==0:
                fq*=z*z
                if z<0:sgn=-sgn
            else:
                fq*=F(6-z*(z+a),2)
                z+=a
                if abs(z)>2:fq=F(0);break
        if fq:out.append((m,z,sgn*radical(fq)))
    return tuple(out)

@cache
def terms(word):
    return [(m,n,digits(v)) for m,n,v in physical(word)]

def mbound(v):
    # 128-bit downward approximation, signed independently below.
    assert 0<=v<=1
    return isqrt((v.numerator<<256)//v.denominator)

class Magnetic:
    def __init__(self,tensor):
        self.t=tensor
        d=tensor.dims
        self.loc={}
        self.n={}
        for q in range(-max(d),max(d)+1):
            n=0
            for j in d:
                if abs(q)<=j:
                    self.loc[j,q]=slice(n,n+d[j]);n+=d[j]
            self.n[q]=n
        assert max(self.n.values())<=221
        self.A={}
        for m in range(-2,3):
            for q,n in self.n.items():
                if q+m not in self.n:continue
                A=np.zeros((self.n[q+m],n),dtype=object)
                for (j,l),D in tensor.W.items():
                    if abs(m+q)>j or abs(q)>l:continue
                    z=int(intertwiner(j,l)[m+2][m+q+j,q+l])
                    if not z:continue
                    a=F(comb(4,m+2)*comb(2*l,l+q)*z*z,comb(2*j,j+q+m)*coeff(j,l))
                    c=mbound(a)*(1 if z>0 else -1)
                    A[self.loc[j,q+m],self.loc[l,q]]=(D*c)//2**176
                self.A[m,q]=digits(A)
    def embed(self,sec,v):
        # True input vector is the binary64 proposal embedded exactly
        # in the orthonormal angular basis. The dyadics are only evaluation centers.
        s=sec.s
        assert np.max(np.abs(v))<1000
        raw=iquant(v,2**110)
        return self.embed_grid(sec,raw)
    def embed_grid(self,sec,raw):
        # Exact dyadic angular vector on the proposal grid.
        s=sec.s
        assert raw.shape==(sec.shape[0],) and raw.dtype==object
        assert all(type(a)==int for a in raw)
        assert max(abs(a) for a in raw)<=1000*2**110
        X={(q+s,q):np.zeros((self.n[q+s],n),dtype=object)
           for q,n in self.n.items() if q+s in self.n}
        for (j,k),(sl,i,b,o) in sec.loc.items():
            for flip in (False,True):
                if flip and not o.any():continue
                l,h=(k,j) if flip else (j,k)
                phase=sec.sign*(-1)**(j+k-s) if flip else 1
                r,c=(b,i) if flip else (i,b)
                for q in range(-h,l-s+1):
                    v0=F(comb(l+h-s,h+q)**2,comb(2*l,l+q+s)*comb(2*h,h+q))/g(l,h,s)
                    z=mbound(v0)
                    f=mbound(v0/2)
                    y=X[q+s,q][self.loc[l,q+s],self.loc[h,q]]
                    if not flip and np.any(~o):y[r[~o],c[~o]]=(raw[sl][~o]*z)//2**158
                    if o.any():y[r[o],c[o]]=(raw[sl][o]*phase*f)//2**158
        return {k:digits(y) for k,y in X.items()}
    def extract(self,sec,Y):
        # Proposal only. Output is not used by any accepting bound.
        s=sec.s;d=sec.tensor.dims
        out={p:np.zeros((d[p[0]],d[p[1]]),float) for p in sec.keys}
        for (r,q),M in Y.items():
            assert r-q==s
            x=fl(M)
            for j,k in sec.keys:
                if abs(r)>j or abs(q)>k:continue
                f=F(comb(j+k-s,k+q)**2,comb(2*j,j+r)*comb(2*k,k+q))/g(j,k,s)
                out[j,k]+=np.sqrt(float(f))*x[self.loc[j,r],self.loc[k,q]]
        return sec.pack(out)
    def apply(self,X,word=(),adj=False):
        # A left Kraus term raises the output magnetic index by m,
        # a right Kraus term raises the other by n.
        Y={}
        for (r,q),x in X.items():
            for m,n,c in terms(word):
                rp,qp=(r-m,q-n) if adj else (r+m,q+n)
                if rp not in self.n or qp not in self.n:continue
                if adj:
                    a=self.A[m,rp].transpose(0,2,1)
                    b=self.A[n,qp]
                else:
                    a=self.A[m,r]
                    b=self.A[n,q].transpose(0,2,1)
                z=mm(mm(a,x),b)
                if word:z=times(c,z)
                if (rp,qp) not in Y:Y[rp,qp]=z.copy()
                else:Y[rp,qp]+=z
        return {p:carry(z) for p,z in Y.items()}

    def tiles(self,X,Y,progress=None):
        """T,B,V,W with V and W evaluated only against the left state."""
        t=self.apply
        labels=(-1,0,1)
        tx=t(X); ty=t(Y,adj=True)
        tx2=t(tx);ty2=t(ty,adj=True)
        if progress:progress("T")
        px={i:t(X,(i,)) for i in labels}
        py={i:t(Y,(i,),True) for i in labels}
        hx=combine(*(t(px[-i],(i,)) for i in labels))
        hy=combine(*(t(py[i],(-i,),True) for i in labels))
        bx=combine(hx,scale(KAPPA,tx2))
        by=combine(hy,scale(KAPPA,ty2))
        if progress:progress("B")
        v=2*KAPPA*dot(Y,hx)+KAPPA**2*dot(ty,tx)
        w=2*KAPPA*(dot(hy,tx)+dot(ty,hx))+2*KAPPA**2*dot(ty,tx2)
        for i in labels:
            for j in labels:
                v+=dot(t(Y,(i,j),True),t(X,(-i,-j)))
                if j==-i:w+=2*dot(py[i],t(px[-j],(-i,j)))
                else:
                    w+=dot(py[i],t(px[-j],(-i,j)))
                    w+=dot(py[i],t(px[-j],(j,-i)))
            if progress:progress(f"V/W {i}")
        return tx,ty,bx,by,v,w
