"""Second independent contraction for the scalar transfer modes.

All accepting products are exact integers. Only proposals and balanced leg
midpoints use energy/core.py. Physical words are contracted at an endpoint,
with independently generated primitive transvectants. No magnetic tiles or
response routine from the candidate are used.
"""
from fractions import Fraction as F
from itertools import product
from functools import cache
from math import comb,isqrt
from time import perf_counter
from pathlib import Path
import sys,os,json,gc
import numpy as np
import psutil
from scipy.sparse.linalg import eigs,gmres,LinearOperator
from stationary_recheck import read_tensor,one,form,HASH
from jet_recheck import HOME,head,analyze
sys.path.insert(0,str(HOME))
import core
d,m=read_tensor()
D=2**128
DEN=10**14
K=476124819623059
R=2**96
clock=perf_counter()

def progress(*message):
    print(round(perf_counter()-clock,3),*message,flush=True)
def legs(t):
    B={}
    for (j,k),w in t.W.items():
        a=one(j,k)
        assert a<2**30 and max(d.values())<=43
        def conv(y):
            u=isqrt((y*y)//a)
            return u if y>=0 else -u
        B[j,k]=np.vectorize(conv,otypes=[object])(w)
    # Per normalized leg and then per full Kraus operator.
    v=F(1,2**110)+F(43*2**15,D)
    assert v<F(1,2**106) and len(m)*21*v*v<F(1,2**200)
    for l in range(1,4):
        assert F(5**(2*l)*162*2*l*3**(2*l-1),2**100)<F("1e-20")
    return B

@cache
def words(n):return tuple(product(range(5),repeat=n))
@cache
def action(n,i):
    """DEN times Y_i in the binomial physical gauge, an integer matrix."""
    idx=words(n);mat=np.zeros((len(idx),len(idx)),dtype=object)
    for t,w in enumerate(idx):
        a,b=w[i:i+2]
        mat[t,t]=K+(a-2)*(b-2)*DEN
        for s,r in [(1,(a+1)*(5-b)),(-1,(5-a)*(b+1))]:
            if 0<=a+s<=4 and 0<=b-s<=4:
                num=idx.index(w[:i]+(a+s,b-s)+w[i+2:])
                mat[num,t]=r*(DEN//2)
    return mat

def table(paths):
    j,l=paths[0][0],paths[0][-1]
    n=len(paths[0])-1
    vec=np.zeros((len(paths),5**n),dtype=object)
    wt=np.zeros(5**n,dtype=object)
    for t,w in enumerate(words(n)):
        m0=2*n-sum(w)-j
        if abs(m0)>l:continue
        v=comb(2*l,l+m0)
        for a in w:v*=comb(4,a)
        wt[t]=v
        for b,p in enumerate(paths):
            z=1;q=m0
            for i in range(n-1,-1,-1):
                z*=form(p[i],p[i+1]).get((w[i],q+p[i+1]),0)
                q+=w[i]-2
            assert q==-j
            vec[b,t]=z
    if n==1:
        ans=(vec*wt)@vec.T
        assert ans.shape==(1,1) and ans[0,0]==one(j,l)
        return [ans]
    ys=vec@action(n,0).T
    if n==2:
        G=(vec*wt)@ys.T
        assert np.array_equal(G,G.T)
        return [G,(ys*wt)@ys.T]
    assert n==3
    other=vec@action(n,1).T
    G=(ys*wt)@other.T
    return [G+G.T]

def tiles(B,k):
    by={}
    for route in product(d,repeat=k+1):
        if all((a,b) in B for a,b in zip(route,route[1:])):
            by.setdefault((route[0],route[-1]),[]).append(route)
    for (j,l),routes in by.items():
        mats=[]
        for p in routes:
            z=B[p[0],p[1]]
            for t in range(1,k):z=z@B[p[t],p[t+1]]
            mats.append(z)
        yield j,l,mats,table(routes)

class State:
    def __init__(self,w,dual,scale):self.w=w;self.dual=dual;self.scale=scale
    def approx(self,sec):
        x=np.zeros(sec.shape[0])
        for (j,k),(s,i,h,o) in sec.loc.items():
            assert j==k
            x[s]=np.array(self.w[j][i,h]/self.scale,dtype=float)*np.sqrt(
                (1.+o)*(2*j+1)**(1-2*self.dual))
        return x

def lift(x,sec,dual):
    w={j:np.zeros((dim,dim),dtype=object) for j,dim in d.items()}
    assert sec.s==0
    for (j,k),(s,ii,hh,off) in sec.loc.items():
        assert j==k
        for i,h,v,y in zip(ii,hh,x[s],off):
            x0=F(float(v))*R
            a=x0**2*F(2*j+1)**(2*dual-1)/(2 if y else 1)
            z=isqrt(a.numerator//a.denominator)
            if v<0:z=-z
            w[j][i,h]=z
            w[j][h,i]=sec.sign*z
    return State(w,dual,R)

def dot(x,y):
    v=F(0)
    for j in d:v+=F(2*j+1)**(1-x.dual-y.dual)*sum((x.w[j]*y.w[j]).flat)
    return v/(x.scale*y.scale)

def norm(*pairs):
    v=sum(a*b*dot(x,y) for a,x in pairs for b,y in pairs)
    assert v>=0
    return F(isqrt((v.numerator<<256)//v.denominator)+1,D)

def forward(T,x):
    dual=x.dual
    z={j:np.zeros((n,n),dtype=object) for j,n in d.items()}
    for j,l,mats,fields in T:
        g=fields[0]
        for i,a in enumerate(mats):
            b=sum((w*v for w,v in zip(g[i],mats) if w),np.zeros_like(a))
            if dual:z[l]+=(a.T@x.w[j])@b
            else:z[j]+=(a@x.w[l])@b.T
    scale=x.scale*D**2 if len(T)==46 else x.scale*D**4*DEN
    return State(z,dual,scale)

def projected(T,x,y,length):
    scalar=0
    for j,l,mats,fields in T:
        g=fields[-1]
        for i,a in enumerate(mats):
            z=(y.w[j].T@a)@x.w[l]
            b=sum((w*v for w,v in zip(g[i],mats) if w),np.zeros_like(a))
            scalar+=sum((z*b).flat)
    assert not x.dual and y.dual
    return F(scalar,D**(2*length)*x.scale*y.scale*DEN**2)

def proposal(sec,which):
    vec=[]
    for mat in (sec,sec.T):
        a,w=eigs(mat,k=7,which="LM",v0=np.random.default_rng(74894).normal(size=sec.shape[0]),
                 tol=1e-14,maxiter=800)
        ind=np.argmin(abs(a-float(which)))
        assert abs(a[ind]-float(which))<1.e-8
        b=w[:,ind].real
        vec.append(b/np.linalg.norm(b))
    if vec[0]@vec[1]<0:vec[0]*=-1
    return vec

def solve(sec,a,x,y,f):
    t=LinearOperator(sec.shape,dtype=float,matvec=lambda z:float(a)*z-sec@z+x*((y@z)/(y@x)))
    z,flag=gmres(t,f,rtol=1e-10,atol=0.,restart=64,maxiter=12)
    assert flag==0
    return z

def measure(T,B,C,sec,loc):
    x0,y0=proposal(sec,loc[0])
    x=lift(x0,sec,0);y=lift(y0,sec,1)
    tx=forward(T,x);ty=forward(T,y)
    dx=dot(y,x);a=dot(y,tx)/dx
    assert dot(y,tx)==dot(ty,x)
    bx=forward(B,x);by=forward(B,y)
    assert dot(y,bx)==dot(by,x)
    b=dot(y,bx)/(a*dx)
    progress("ordinary and first response",float(a),float(b))
    u=lift(solve(sec,a,x0,y0,bx.approx(sec)/float(a)-float(b)*x0),sec,0)
    z=lift(solve(sec.T,a,y0,x0,by.approx(sec)/float(a)-float(b)*y0),sec,1)
    tu=forward(T,u);tz=forward(T,z)
    v=projected(B,x,y,2)
    progress("V",float(v))
    w=projected(C,x,y,3)
    progress("W",float(w))
    rec=dict(d=dx,nx=norm((1,x)),ny=norm((1,y)),ytx=dot(y,tx),ybx=dot(y,bx),
        rx=norm((1,tx),(-a,x)),ry=norm((1,ty),(-a,y)),
        nbx=norm((1,bx)),nby=norm((1,by)),v=v,w=w,
        nu=norm((1,u)),nv=norm((1,z)),byu=dot(by,u),yu=dot(y,u),vbx=dot(z,bx),
        vx=dot(z,x),vu=dot(z,u),vtu=dot(z,tu),
        ru=norm((1/a,bx),(-b,x),(-a,u),(1,tu)),
        rv=norm((1/a,by),(-b,y),(-a,z),(1,tz)))
    progress("residuals",*[float(rec[k]) for k in ("rx","ry","ru","rv")])
    return dict(sha=HASH,measured=rec)

def main():
    assert psutil.virtual_memory().available>2**30
    assert all(os.getenv(k)=="1" for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    t=core.Tensor()
    b=legs(t);progress("legs")
    T=list(tiles(b,1));Y=list(tiles(b,2));progress("T and B")
    C=list(tiles(b,3));progress("W",len(C))
    data=json.loads((HOME/"blocks.json").read_text())["blocks"]
    ref=json.loads((HOME/"jets.json").read_text())["records"]
    for sg in (1,-1):
        sec=core.Sector(t,0,sg)
        key=f"0:{sg}"
        _,heads=analyze(data[key])
        for i,loc in heads.items():
            label=f"{key}:{i}"
            rec=measure(T,Y,C,sec,loc)
            vals=head(rec,loc)
            progress(label,[b.decimal() for b in vals])
            if label in ref:
                for x,y in zip(vals,head(ref[label],loc)):
                    assert max(x.l,y.l)<=min(x.u,y.u)
                progress("all three candidate intervals intersect")
            progress("peak bytes",getattr(psutil.Process().memory_info(),"peak_wset","unavailable"))
            if "--first" in sys.argv:return
if __name__=="__main__":main()
