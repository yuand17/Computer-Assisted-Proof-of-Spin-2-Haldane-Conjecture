"""Integer certificates for ordinary D1573 transfer blocks. No BLAS error bound.

An optional ENERGY_PURE=1 replaces the exact small integer dense products
by int64 multiplication. Floating eigensolves and Cholesky only propose
arrays. In the dense pass the same scratch memory holds the double proposal
and then two signed 32-bit integer arrays, with no on-disk large matrix.
"""
from fractions import Fraction as F
from math import comb,isqrt
from functools import cache
from hashlib import sha256
from pathlib import Path
import json,time,os,sys,argparse,gc
import psutil,numpy as np
from scipy.sparse.linalg import eigs
from scipy.linalg.blas import dsyrk
from scipy.linalg.lapack import dpotrf
from core import HERE,SHA,clean,Tensor,Sector,GAUGE_SHA,LEGS_SHA,jwrite,up,rootup,coeff,g,intertwiner,approx_radical
from magnetic import PURE,Magnetic,dot,norm,norm_linear
from measure4 import td,residual
from tile_ops import lifted
from header6 import header,HEAD_SHA
from wide6 import guard
from proposal6 import check_scratch,ordinary_path,SCRATCH

FGRID=1<<48
CUT=1<<24
D=1<<26
DU=1<<45
DJ=1<<25
GOAL=F(".844")
OFFSET=-(-GOAL**2*D**2//1)
BLAS=np.int64 if PURE else np.float64

def imax(a):return max(int(a.max(initial=0)),-int(a.min(initial=0)))

def row_squares(x,bound):
    # Bound <= 4*D^2. No unproved row norm is used before checking it.
    assert x.ndim==2 and x.shape[1]<=17000 and x.dtype in (np.int64,np.int32)
    assert imax(x)<=2*D and bound<=4*D**2
    s=np.zeros(len(x),np.int64)
    for i in range(0,x.shape[1],256):
        y=x[:,i:i+256]
        z=np.einsum("ij,ij->i",y,y,dtype=np.int64)
        assert int(z.max(initial=0))<=bound
        s+=z
    assert int(s.max(initial=0))<=bound
    return s

def norm_upper(x):
    # Exact integer ceiling by componentwise upward rescaling.
    assert x.dtype==np.int64 and 0<x.size<2**28
    a=imax(x)
    if not a:return 0
    bits=(62-x.size.bit_length())//2
    sh=max(0,a.bit_length()-bits)
    y=np.abs(x)
    if sh:y=((y-1)>>sh)+1
    z=int(np.sum(y*y))
    return (1+isqrt(z-1))<<sh

@cache
def angular(s,j,k,l,h,x,y):
    b=0
    for m in range(-2,3):
        r=-k-m
        if not -h<=r<=l-s:continue
        a=int(intertwiner(j,l)[m+2][j-k+s,l+r+s])
        d=int(intertwiner(k,h)[m+2][0,h+r])
        b+=comb(4,m+2)*a*d*comb(l+h-s,h+r)
    q=g(j,k,s)/g(l,h,s)/coeff(j,l)/coeff(k,h)*F(2)**(x-y)
    z=approx_radical(b,q,2**128)
    assert abs(z)<23
    return int(z*2**128)

def leg(w,c):
    # Scale c is 2^128, and W is represented at the same scale.
    x=((w*c+(1<<207))>>208).astype(np.int64)
    assert imax(x)<47*FGRID
    return x>>24,x&(CUT-1)

def mul48(P,Q):
    p,v=P;q,w=Q
    return p*q+((p*w+q*v+((v*w)>>24))>>24)

class Geometry:
    def __init__(self,sec):
        self.n=sec.shape[0]
        s=sec.s;W=sec.tensor.W
        assert all(v.dtype==object for v in W.values())
        assert max(max(abs(int(a)) for a in v.flat) for v in W.values())<2**129
        base={}
        for (j,k),(sl,i,h,o) in sec.loc.items():
            for x in (0,1):
                a=(o==x)
                if not np.any(a):continue
                base[j,k,x]=(np.flatnonzero(a)+sl.start,i[a],h[a])
        second={p:leg(v,2**128) for p,v in W.items()}
        assert all(imax(v[0])<=2*CUT for v in second.values())
        self.plan=[]
        for (j,k,x),(out,ik,jk) in base.items():
            hits=[]
            for (l,h,y),(inn,u,v) in base.items():
                for flip in range(y+1):
                    a,b=(h,l) if flip else (l,h)
                    if (j,a) not in W or (k,b) not in W:continue
                    c=angular(s,j,k,a,b,x,y)
                    if flip:c*=sec.sign*(-1)**(l+h-s)
                    if not c:continue
                    p=leg(W[j,a],c)
                    q=second[k,b]
                    ii,jj=(v,u) if flip else (u,v)
                    hits.append((inn,ii,jj,p,q))
            self.plan.append((out,ik,jk,hits))
    def rows(self,i,h):
        z=np.zeros((h-i,self.n),dtype=np.int64)
        for out,f,g,hits in self.plan:
            if out[-1]<i or out[0]>=h:continue
            use=(out>=i)&(out<h)
            r=out[use]-i
            if not len(r):continue
            a=f[use,None];b=g[use,None]
            for c,x,y,P,Q in hits:
                t=mul48((P[0][a,x],P[1][a,x]),(Q[0][b,y],Q[1][b,y]))
                z[np.ix_(r,c)]+=t
        assert imax(z)<=220*FGRID
        return z

def propose_columns(sec,vals,path,write):
    n=sec.shape[0];k=len(vals)
    if path.exists():
        with np.load(path,allow_pickle=False) as z:
            assert str(z["legs"])==LEGS_SHA and str(z["heads"])==HEAD_SHA
            U=z["U"].copy();V=z["V"].copy()
    else:
        x0=np.random.default_rng(4444+sec.s*5+sec.sign).normal(size=n)
        a,u=eigs(sec,k=15,which="LM",tol=2e-13,v0=x0,maxiter=1000)
        idx=[int(np.argmin(abs(a-float(v)))) for v in vals]
        assert len(set(idx))==k
        U=np.rint(u[:,idx].real*DU).astype(np.int64)
        x=U.astype(float)/DU
        h=np.column_stack([sec.T@q for q in x.T])
        w=np.linalg.solve(x.T@x,h.T).T
        V=np.rint(w*DJ).astype(np.int64)
        if write:
            assert path.parent==SCRATCH and not path.exists()
            SCRATCH.mkdir(parents=True,exist_ok=True)
            np.savez_compressed(path,U=U,V=V,legs=LEGS_SHA,heads=HEAD_SHA)
    assert U.shape==V.shape==(n,k) and U.dtype==V.dtype==np.int64
    assert imax(U)<=DU and imax(V)<=2*DJ
    return U,V

def head(sec,mag,vals,write):
    n=sec.shape[0];k=len(vals)
    if not k:return None,None,dict()
    check_scratch()
    path=ordinary_path(sec.s,sec.sign)
    U,V=propose_columns(sec,vals,path,write)
    u=U.astype(object)
    gram=u.T@u-DU**2*np.eye(k,dtype=object)
    g=up(rootup(F(sum(int(x)**2 for x in gram.flat),DU**4)))
    assert g<F(".05")
    r=[];l=[]
    for j,a in enumerate(vals):
        v=U[:,j].astype(float)/DU
        x=lifted(mag.embed(sec,v))
        assert x[2]<F("1.01")
        for adj,dest in ((False,r),(True,l)):
            z=td(x,mag,adj)
            dest.append(residual((1,z),(-a,x)))
    rr=rootup(sum(x*x for x in r));ll=rootup(sum(x*x for x in l))
    assert rr<F("1e-8") and ll<F(".009"),(float(rr),float(ll))
    J=(U+(1<<19))>>20
    row_squares(J,D**2)
    s=row_squares(V,D**2)
    vf=rootup(F(sum(map(int,s)),DJ**2))
    assert vf<6
    digest=sha256(U.astype("<i8").tobytes()+V.astype("<i8").tobytes()).hexdigest()
    return J,V,dict(gram=g,right=rr,left=ll,vf=vf,projections=digest)

def asdot(a):return np.ascontiguousarray(a,dtype=BLAS)

def assemble(geo,J,V,lo,hi,trace=False):
    z=geo.rows(lo,hi)
    u=0
    if trace:
        t=(z+(1<<21))>>22
        u=sum(map(int,row_squares(t,4*D**2)))
        del t
    z<<=2
    if J is not None:
        v=asdot(J[lo:hi])@asdot(V).T
        z-=v.astype(np.int64)
        del v
    z+=1<<23;z>>=24
    assert imax(z)<=D
    return z,u

def proposal(geo,J,V,panel=192):
    n=geo.n
    A=np.zeros((n,n),float,order="F")
    A.flat[::n+1]=OFFSET/D**2
    total=0
    for lo in range(0,n,panel):
        hi=min(lo+panel,n)
        q,z=assemble(geo,J,V,lo,hi,True)
        total+=z
        x=q.astype(np.float64)/D
        tmp=dsyrk(alpha=-1.,a=x.T,lower=1,c=A,beta=1.,overwrite_c=1)
        assert np.shares_memory(tmp,A)
        del x,q,tmp
    f=up(rootup(F(total,D**2))+n*(F(1,2*D)+F(120,FGRID)))
    assert f<25
    L,info=dpotrf(A,lower=1,clean=0,overwrite_a=1)
    assert info==0 and np.shares_memory(A,L),info
    assert A.flags.f_contiguous
    # For column j, output uses four bytes per position, input uses eight.
    # A whole panel is copied before overwriting already read columns.
    buf=A.ravel(order="F").view(np.int32).reshape(2,n,n)
    assert np.shares_memory(buf,L)
    H=buf[0];M=buf[1]
    for lo in range(0,n,panel):
        hi=min(lo+panel,n)
        y=np.rint(L[:,lo:hi].T*D)
        for i in range(lo,hi):y[i-lo,:i]=0
        assert np.all(np.isfinite(y)) and np.max(np.abs(y))<=D
        H[lo:hi]=y.astype(np.int32)
        del y
    for lo in range(0,n,panel):
        hi=min(lo+panel,n)
        q,_=assemble(geo,J,V,lo,hi)
        M[lo:hi]=q.astype(np.int32)
        del q
    return M.T,H.T,f

def check_arrays(R,H,panel=320):
    n=len(R)
    assert H.shape==R.shape==(n,n)
    for lo in range(0,n,panel):
        hi=min(lo+panel,n)
        for x in [R,H]:row_squares(x[lo:hi],D**2)
        for i in range(lo,hi):assert not np.any(H[i,i+1:])
    e2=0
    for i in range(0,n,panel):
        hi=min(i+panel,n)
        A=asdot(R[i:hi]);B=asdot(H[i:hi,:hi])
        for j in range(0,hi,panel):
            hj=min(j+panel,n)
            z=A@asdot(R[j:hj]).T
            z+=B[:,:hj]@asdot(H[j:hj,:hj]).T
            a=z.astype(np.int64)
            if i==j:a.flat[::len(a)+1]-=OFFSET
            e2+=(1 if i==j else 2)*norm_upper(a)**2
            del a,z
        del A,B
    return rootup(F(e2,D**4))

def check(n,k,r,vf):
    err=n*(F(1,2*D)+F(120,FGRID))
    headerr=rootup(F(n*k,(2*DJ)**2))*vf
    q=rootup(F(OFFSET,D**2)+r)+err+headerr
    assert q<F(".845"),[float(x) for x in (r,err,headerr,q)]
    return up(q,10**12)

def run(t,mag,vals,s,e,write):
    a=Sector(t,s,e);n=a.shape[0];k=len(vals)
    if not n:return dict(n=n,k=0,J=s,parity=e)
    assert n<=17000 and k<=16 and psutil.virtual_memory().available>5*2**30
    clock=time.monotonic()
    def tick(msg):print(s,e,n,msg,round(time.monotonic()-clock,3),psutil.Process().memory_info().peak_wset,flush=True)
    tick("start")
    J,V,h=head(a,mag,vals,write);tick("heads")
    g=Geometry(a)
    R,H,f=proposal(g,J,V);tick("proposal")
    residual=check_arrays(R,H)
    q=check(n,k,residual,h.get("vf",0))
    tick(f"done bound {float(q)}")
    return dict(J=s,parity=e,n=n,k=k,transfer_fn=f,gram_res=residual,q=q,head=h,elapsed=round(time.monotonic()-clock,3),peak=int(psutil.Process().memory_info().peak_wset))

def main():
    p=argparse.ArgumentParser()
    p.add_argument("spins",type=int,nargs="+")
    p.add_argument("--sign",type=int,nargs="+",default=[-1,1])
    p.add_argument("--record",action="store_true")
    p.add_argument("--resume",action="store_true")
    p.add_argument("--compare",action="store_true")
    p.add_argument("--require-frozen",action="store_true")
    p.add_argument("--output",default="integer_blocks.json")
    p.add_argument("--seconds",type=int,default=7200)
    args=p.parse_args()
    assert 0<args.seconds<=10800
    guard(args.seconds)
    data=header()
    path=HERE/args.output;assert path.resolve().parent==HERE
    labels=dict(sha=SHA,gauge=GAUGE_SHA,legs=LEGS_SHA,heads=HEAD_SHA)
    z={**labels,"blocks":{}}
    if args.compare:
        assert not args.record and not args.resume
        ref=json.loads(path.read_bytes())
        assert all(ref[k]==v for k,v in labels.items())
    if path.exists() and args.resume:
        z=json.loads(path.read_text());assert all(z[k]==v for k,v in labels.items())
    t=Tensor();mag=Magnetic(t)
    for s in args.spins:
        for e in args.sign:
            key=f"{s}:{e}"
            if key in z["blocks"]:continue
            vals=list(map(F,data["centers"][key]))
            if args.require_frozen and vals:assert ordinary_path(s,e).is_file()
            u=run(t,mag,vals,s,e,args.record)
            if args.compare:
                expected=ref["blocks"][key]
                for fld in ("J","parity","n","k","transfer_fn"):
                    assert clean(u.get(fld))==expected.get(fld)
                if args.require_frozen:assert clean(u.get("head"))==expected.get("head")
                # Gram residuals need only pass independently. LAPACK proposes a factor.
                print(s,e,"MATCH",flush=True)
            z["blocks"][key]=u
            if args.record:
                tmp=path.with_suffix(".partial")
                jwrite(tmp,z);tmp.replace(path)
            gc.collect()
if __name__=="__main__":main()
