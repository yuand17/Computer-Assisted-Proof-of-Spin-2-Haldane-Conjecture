"""Exact spin-sector geometry and balancing for the D1573 periodic trial.

The proposals use binary64. The accepted similarity error and rational bounds do
not depend on how the proposals were obtained. -B and single-thread BLAS advised.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import sys, json, math, time
from math import comb, isqrt
import numpy as np
from scipy.linalg import eigh
from scipy.sparse.linalg import LinearOperator

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[2]
OLD=BASE/"2026-12-10_yuand17_10de5579"
SRC=BASE/"2026-12-01_yuand17_ad16b1b8"/"workers"/"variational"
DATA=OLD/"workers"/"field26"/"energy"/"trial_further.json"
SHA="e432b20167c44f83d088d93ac1e130a4b10c662466cfe6de411f443cfd873be4"
KAPPA=F("4.76124819623059")
sys.path.insert(0,str(SRC))
from stationary_trial import reduced_tensor,intertwiner,WEIGHTS
S=10**16

def up(x,grid=2**120): return F(-(-x*grid//1),grid)
def rootup(x,grid=2**120):
    x=F(x); assert x>=0
    return F(1+isqrt((x.numerator*grid**2)//x.denominator),grid)
def maxrow(x): return int(max(sum(abs(int(v)) for v in row) for row in x))
def maxabs(x): return int(max(abs(int(v)) for v in x.flat))
def frob2int(x): return sum(int(v)**2 for v in x.flat)
def iquant(x,scale):
    return np.vectorize(lambda v: int(round(float(v)*scale)),otypes=[object])(x)
def power2(x): return x*x
def approx_radical(c,r,den=2**160):
    # Return a dyadic lower approximation in absolute value, with its sign.
    r=F(r); assert r>=0
    w=isqrt((c*c*r.numerator*den**2)//r.denominator)
    return F(w if c>=0 else -w,den)
def clean(v):
    if isinstance(v,dict):return {str(k):clean(x) for k,x in v.items()}
    if isinstance(v,(list,tuple)):return [clean(x) for x in v]
    if isinstance(v,F):return str(v)
    if isinstance(v,np.integer):return int(v)
    return v
def jwrite(path,data):
    path=Path(path)
    assert path.resolve().parent==HERE
    path.write_text(json.dumps(clean(data),indent=1)+"\n")

@cache
def coeff(j,k):
    return sum(WEIGHTS[m]*int(p[0,t])**2*comb(2*k,t)
               for m,p in enumerate(intertwiner(j,k)) for t in range(2*k+1))
@cache
def g(j,k,s):
    return sum(F(comb(j+k-s,k+q)**2,comb(2*j,j+q+s)*comb(2*k,k+q))
               for q in range(-k,j-s+1))
@cache
def ang(s,j,k,l,h):
    # Output magnetic pair (s-k,-k), the endpoint in the highest-weight basis.
    c=0
    for m in range(-2,3):
        q=-k-m
        if not -h<=q<=l-s:continue
        a=int(intertwiner(j,l)[m+2][j-k+s,l+q+s])
        b=int(intertwiner(k,h)[m+2][0,h+q])
        c+=WEIGHTS[m+2]*a*b*comb(l+h-s,h+q)
    rho=g(j,k,s)/g(l,h,s)/coeff(j,l)/coeff(k,h)
    y=approx_radical(c,rho)
    assert abs(y)<=16
    return float(y)

def propose(dims,w):
    A={k:x.astype(float)/S for k,x in w.items()}
    y={j:np.eye(d) for j,d in dims.items()}
    for _ in range(300):
        z={j:np.zeros((d,d)) for j,d in dims.items()}
        for (j,k),x in A.items():
            z[k]+=(2*j+1)/(2*k+1)*coeff(j,k)*(x.T@y[j]@x)
        fac=max(np.max(np.abs(u)) for u in z.values())
        y={j:u/fac for j,u in z.items()}
    G={}; H={}
    for j in y:
        ev,u=eigh(y[j]);assert ev.min()>0
        G[j]=ev[:,None]**.25*u.T
        H[j]=u*ev[None,:]**(-.25)
    return G,H

GAUGE_SHA="0627a419935588d887bd87e810b67f45f3957be07f0fd4926d852152a2454426"
LEGS_SHA="fd3911258c368e761263cfd929bdee9ee79d534495321c91e4ced1749e307945"

def frozen_gauge(dims):
    raw=(HERE/"frozen_gauge.json").read_bytes()
    assert sha256(raw).hexdigest()==GAUGE_SHA
    data=json.loads(raw)
    assert data["sha"]==SHA
    def side(key):
        x={int(j):np.array(a,dtype=object) for j,a in data[key].items()}
        assert set(x)==set(dims)
        for j,d in dims.items():
            assert x[j].shape==(d,d) and all(type(v)==int for v in x[j].flat)
        return x
    return side("G"),side("H")

def integer_leg_digest(W):
    z={str(j):[[int(v) for v in row] for row in a] for j,a in W.items()}
    return sha256(json.dumps(z,sort_keys=True,separators=(",",":")).encode("ascii")).hexdigest()

class Tensor:
    def __init__(self):
        raw=DATA.read_bytes()
        assert sha256(raw).hexdigest()==SHA
        dims,w=reduced_tensor(json.loads(raw))
        assert sum((2*j+1)*d for j,d in dims.items())==1573
        self.dims=dims
        G,H=frozen_gauge(dims)
        p=2**120
        # Two exact Newton-Schulz steps. G/p is the chosen similarity.
        # H/den is only an approximation to its inverse.
        den=p
        for _ in range(2):
            H={j:H[j]@(2*p*den*np.eye(d,dtype=object)-G[j]@H[j]) for j,d in dims.items()}
            den=p*den*den
        gap=max(rootup(F(frob2int(G[j]@H[j]-p*den*np.eye(d,dtype=object)),(p*den)**2),2**180)
                for j,d in dims.items())
        assert gap< F(1,2**120)
        self.gap=gap
        self.den=p*den*S
        self.raw={(j,k):G[j]@x@H[k] for (j,k),x in w.items()}
        # Exact scaled leg B_jk = sqrt(c_jk) G_j A_jk G_k^{-1}.
        # Store a dyadic midpoint W with Frobenius error less than 2^-110.
        self.W={}
        self.B={}
        for (j,k),x in self.raw.items():
            r=coeff(j,k)
            assert F(r*frob2int(x),self.den**2)<64**2
            def convert(v):
                z=isqrt(int(v)**2*r*(2**128)**2//self.den**2)
                return z if v>=0 else -z
            D=np.vectorize(convert,otypes=[object])(x)
            self.W[j,k]=D
            self.B[j,k]=np.array(D,dtype=float)*2.**(-128)
        assert integer_leg_digest(self.W)==LEGS_SHA
        self.total_error=up(64*gap/(1-gap)+F(43,2**128),2**155)
        assert self.total_error<F(1,2**110)
        self.norms=self.marginal_bounds()
    def marginal_bounds(self):
        d=self.dims
        I={j:np.eye(n,dtype=object) for j,n in d.items()}
        mm=[]
        for dual in [False,True]:
            X={j:(2*j+1 if dual else 1)*x for j,x in I.items()}
            arr=[]
            for ell in (1,2,3):
                Y={j:np.zeros_like(x) for j,x in I.items()}
                for (j,k),b in self.W.items():
                    if dual:Y[k]+=b.T@X[j]@b
                    else:Y[j]+=b@X[k]@b.T
                X=Y
                # Bound the spectral maximum via the norm of the 8th power.
                upper=F(0)
                for j,x in X.items():
                    x2=x@x
                    x4=x2@x2
                    num=rootup(rootup(rootup(F(frob2int(x4)))))
                    upper=max(upper,num/((2*j+1 if dual else 1)*2**(256*ell)))
                # Account for replacing the true B by W/2^128.
                upper+=F(1,10**15)
                if ell==1:assert upper<4
                arr.append(up(upper,10**10))
            mm.append(arr)
        return [up(rootup(x*y),10**9) for x,y in zip(*mm)]
    def report(self):
        return dict(sha=SHA,dimension=sum((2*j+1)*d for j,d in self.dims.items()),
                    gauge_defect=self.gap,leg_defect=self.total_error,channel_norms=self.norms)

class Sector(LinearOperator):
    def __init__(self,tensor,s,sign):
        self.tensor=tensor;self.s=s;self.sign=sign
        loc={}; n=0
        for j,d in tensor.dims.items():
            for k,e in tensor.dims.items():
                if j>k or not abs(j-k)<=s<=j+k:continue
                i,h=np.indices((d,e)).reshape(2,-1)
                if j==k:
                    keep=i<=h if sign==(-1)**s else i<h
                    i,h=i[keep],h[keep]
                if not len(i):continue
                off=(i!=h) if j==k else np.ones(len(i),bool)
                loc[j,k]=(slice(n,n+len(i)),i,h,off)
                n+=len(i)
        self.loc=loc
        self.edges=[]
        keys=sorted(set(loc)|{(k,j) for j,k in loc})
        self.keys=keys
        B=tensor.B
        for j,k in keys:
            for l,h in keys:
                if (j,l) in B and (k,h) in B:
                    c=ang(s,j,k,l,h)
                    if c:self.edges.append(((j,k),(l,h),c*B[j,l],B[k,h]))
        super().__init__(float,(n,n))
    def unpack(self,v):
        d=self.tensor.dims
        out={p:np.zeros((d[p[0]],d[p[1]]),dtype=v.dtype) for p in self.keys}
        for (j,k),(sl,i,h,o) in self.loc.items():
            z=v[sl].reshape(-1)/np.where(o,np.sqrt(2.),1.)
            out[j,k][i,h]=z
            if o.any():out[k,j][h[o],i[o]]=self.sign*(-1)**(j+k-self.s)*z[o]
        return out
    def pack(self,X):
        a=[]
        for (j,k),(sl,i,h,o) in self.loc.items():
            z=X[j,k][i,h].copy()
            if o.any():
                z[o]=(z[o]+self.sign*(-1)**(j+k-self.s)*X[k,j][h[o],i[o]])/np.sqrt(2.)
            a.append(z)
        return np.concatenate(a)
    def _op(self,v,adj=False):
        x=self.unpack(v)
        y={p:np.zeros_like(b) for p,b in x.items()}
        for p,q,a,b in self.edges:
            if adj:y[q]+=a.T@x[p]@b
            else:y[p]+=a@x[q]@b.T
        return self.pack(y)
    def _matvec(self,v):return self._op(v)
    def _rmatvec(self,v):return self._op(v,True)
    def dense(self):
        B=self.tensor.B;s=self.s;sign=self.sign
        A=np.zeros(self.shape,dtype=float,order='F')
        for (j,k),(sl,i,h,o) in self.loc.items():
            for (l,r),(ss,p,q,t) in self.loc.items():
                val=None
                for flip in (False,True):
                    if flip and not t.any():continue
                    a,b=(r,l) if flip else (l,r)
                    if (j,a) not in B or (k,b) not in B:continue
                    c=ang(s,j,k,a,b)
                    if not c:continue
                    u,v=(q,p) if flip else (p,q)
                    term=c*B[j,a][i[:,None],u[None,:]]*B[k,b][h[:,None],v[None,:]]
                    if flip:term*=sign*(-1)**(l+r-s)*t[None,:]
                    val=term if val is None else val+term
                if val is not None:
                    A[sl,ss]=val*np.where(o,np.sqrt(2.),1.)[:,None]/np.where(t,np.sqrt(2.),1.)[None,:]
        return A

if __name__=="__main__":
    from scipy.sparse.linalg import eigs
    t=Tensor()
    print(clean(t.report()))
    for s in range(21):
        for sign in [-1,1]:
            a=Sector(t,s,sign)
            if not a.shape[0]: continue
            print((s,sign,a.shape[0]),end=" ",flush=True)
            if s<=4:
                v=eigs(a,k=13,which='LM',v0=np.random.default_rng(104).normal(size=a.shape[0]),tol=1e-9,return_eigenvectors=False)
                print(np.sort(v.real))
            elif a.shape[0]<2000:
                x=a.dense()
                v=np.random.default_rng(108).normal(size=a.shape[0])
                assert np.linalg.norm(x@v-a@v)<1.e-10
                print("frob",np.linalg.norm(x))
            else:print()
