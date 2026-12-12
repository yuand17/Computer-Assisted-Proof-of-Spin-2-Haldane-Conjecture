"""High-order physical pairings using final charge batches and blocked integer products.

The lower MPO routines use a single edge at a time. Here all physical terms
landing in one magnetic block of a given charge are contracted collectively.
"""
import os,time,sys,threading,json,psutil,gc
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
from core import HERE,Tensor,Sector,up,rootup
from magnetic import Magnetic,PURE,DI,BASE,GRID,DIG,digits,qscale,carry,fl,mm,norm,dot
from tile_ops import lifted,MPO
from split6 import read_tables
from jets import proposals,choose
from measure4 import refine_root

def guard(seconds=3600,memory=3*2**30):
    assert __debug__ and all(os.environ[k]=="1" for k in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"))
    proc=psutil.Process();t=time.monotonic()
    print("pid",proc.pid,"cpu",psutil.cpu_percent(.3),"free",psutil.virtual_memory().available,flush=True)
    assert psutil.virtual_memory().available>5*2**30
    def loop():
        while True:
            if proc.memory_info().rss>memory or time.monotonic()-t>seconds:
                print("guard",proc.memory_info().rss,time.monotonic()-t,flush=True)
                os._exit(91)
            time.sleep(.35)
    threading.Thread(target=loop,daemon=True).start()

def tiles():
    return read_tables()

def charges(side):
    z={0:0}
    for n,m,edges in side:
        w={}
        for i,s,j,c in edges:
            y=z[i]+s%5-s//5
            assert y==w.setdefault(j,y)
        assert len(w)==m
        z=w
    return z

def subset(layer,idx):
    n,m,edges=layer
    d={i:j for j,i in enumerate(idx)}
    return (n,len(idx),[(i,s,d[j],c) for i,s,j,c in edges if j in d])

def norm64(x):
    r=sum(float(v.ravel()@v.ravel()) for v in x.values())
    assert np.isfinite(r) and r<1e10
    return up(rootup(F(r))*(1+F("1e-9"))+F("1e-100"))

def add_digits(Y,C,X):
    # Columns of C correspond to combined (source,mket,mbra) triples.
    # Both C and X are signed digit arrays, not binary64 approximations.
    for i in range(5):
        if not C[i].any():continue
        for j in range(min(5,7-i)):
            Y[i+j]+=C[i]@X[j]

def blocked_pair(A,B,integer):
    """Matrix of exact dot products, or conventional binary64 dot centers."""
    if integer:
        s=np.zeros((len(A)*5,len(B)*5),dtype=np.int64)
    else:s=np.zeros((len(A),len(B)),dtype=float)
    for key in sorted(set().union(*(x.keys() for x in A)) & set().union(*(y.keys() for y in B))):
        X=np.stack([x[key] for x in A])
        Y=np.stack([y[key] for y in B])
        if integer:
            assert X.shape[1]==Y.shape[1]==5
            assert X.shape[2]*X.shape[3]<=221**2
        X=X.reshape(s.shape[0],-1);Y=Y.reshape(s.shape[1],-1)
        for i in range(0,X.shape[1],2048):
            b=X[:,i:i+2048]@Y[:,i:i+2048].T
            s+=b.astype(np.int64) if integer else b
    if integer:
        z=np.zeros((len(A),len(B)),dtype=object)
        for i in range(5):
            for j in range(5):
                z+=s[i::5,j::5].astype(object)*BASE**(8-i-j)
        return z
    return s

def combined_norms(A,C,integer):
    # For every output i, an upper bound on ||sum_j C_ij X_j||.
    if integer:
        # Every terminal pairing and all interpolants are dyadic.
        D=2**110
        U=np.array([[int(c*D) for c in row] for row in C],dtype=object)
        assert all((c*D).denominator==1 for row in C for c in row)
        gram=blocked_pair([a[0] for a in A],[a[0] for a in A],True)
        squares=np.sum((U@gram)*U,axis=1)
        return [rootup(F(int(s),(GRID*D)**2)) for s in squares]
    W=np.asarray(C,dtype=float)
    z=np.zeros(len(W))
    for key in A[0][0]:
        X=np.stack([fl(x[0][key]) if integer else x[0][key] for x in A])
        Z=W@X.reshape(len(A),-1)
        z+=np.einsum("ij,ij->i",Z,Z)
    return [up(rootup(F(float(v)))*(1+F("1e-9"))+F("1e-100")
               +F("1e-12")*sum(abs(c)*(1+x[2]) for c,x in zip(row,A)))
            for v,row in zip(z,C)]

class Wide:
    def __init__(self,mag,integer):
        self.mag=mag;self.integer=integer
        self.A=mag.A if integer else {k:fl(v) for k,v in mag.A.items()}
        if not integer:assert max(np.linalg.norm(v) for v in self.A.values())<10-1e-4
    def init(self,x):
        if self.integer:return x
        z,e,n=x
        y={k:fl(v) for k,v in z.items()}
        return y,up(e+F("4e-15")*(1+n)),norm64(y)
    def layer(self,states,layer,adj):
        n,m,edges=layer
        assert n==len(states) and max(n,m)<=200
        shift=[]
        for x,e,nx in states:
            d={r-q for r,q in x};assert len(d)==1
            shift.append(d.pop())
        groups=defaultdict(lambda:defaultdict(dict))
        labels=defaultdict(dict)
        target={};sgn=-1 if adj else 1
        for i,s,j,c in edges:
            a,b=divmod(s,5);a-=2;b-=2
            d=shift[i]+sgn*(a-b)
            assert d==target.setdefault(j,d)
            assert abs(c)<=F(11,10)
            groups[d][i,a,b][j]=qscale(c) if self.integer else float(c)
            assert (a,b) not in labels[i,j]
            labels[i,j][a,b]=abs(c)
        assert len(target)==m
        out=[{} for _ in range(m)]
        err=[F(0) for _ in range(m)]
        for (i,j),sym in labels.items():
            assert len(sym)==len(set(sym))<=5 and len({a-b for a,b in sym})==1
            x,ex,nx=states[i]
            coeff=sum(sym.values())
            err[j]+=F("1.011")*(max(sym.values())+F(1,2**110))*ex
            if self.integer:
                err[j]+=(F("1.4e-20")*nx+F("6e-21"))*coeff+F("2e-24")*nx
            else:
                err[j]+=(F("4e-12")*coeff+F("1e-14"))*nx+F("1e-100")
        if self.integer:err=[v+F("2e-21") for v in err]
        for d,terms in groups.items():
            js=[j for j in range(m) if target[j]==d]
            slot={j:h for h,j in enumerate(js)}
            items=list(terms)
            assert len(items)<=5*n<=1000
            co=np.zeros((5,len(js),len(items)),dtype=DI) if self.integer else np.zeros((len(js),len(items)))
            for h,p in enumerate(items):
                for j,c in terms[p].items():co[...,slot[j],h]=c
            for r,nr in self.mag.n.items():
                q=r-d
                if q not in self.mag.n:continue
                nq=self.mag.n[q]
                live=[(i,a,b,r-sgn*a,q-sgn*b,h) for h,(i,a,b) in enumerate(items)
                      if (r-sgn*a,q-sgn*b) in states[i][0]]
                if not live:
                    for j in js:out[j][r,q]=np.zeros((5,nr,nq),dtype=DI) if self.integer else np.zeros((nr,nq))
                    continue
                if self.integer:
                    Y=np.zeros((7,len(js),nr*nq),dtype=DI);bs=24
                else:
                    Y=np.zeros((len(js),nr*nq));bs=64
                for lo in range(0,len(live),bs):
                    chunk=live[lo:lo+bs];l=len(chunk)
                    X=np.empty((5,l,nr*nq),dtype=DI) if self.integer else np.empty((l,nr*nq))
                    inds=[]
                    for k,(i,a,b,r0,q0,h) in enumerate(chunk):
                        z=states[i][0][r0,q0]
                        M=self.A[a,r].swapaxes(-1,-2) if adj else self.A[a,r0]
                        N=self.A[b,q] if adj else self.A[b,q0].swapaxes(-1,-2)
                        if self.integer:X[:,k]=mm(mm(M,z),N).reshape(5,-1)
                        else:X[k]=(M@z@N).ravel()
                        inds.append(h)
                    W=np.ascontiguousarray(co[...,inds])
                    if self.integer:add_digits(Y,W,X)
                    else:Y+=W@X
                    del X
                if self.integer:
                    Z=carry(Y).reshape(5,len(js),nr,nq)
                    for i,j in enumerate(js):out[j][r,q]=Z[:,i].copy()
                    del Z
                else:
                    for i,j in enumerate(js):out[j][r,q]=Y[i].reshape(nr,nq).copy()
                del Y
        fn=norm if self.integer else norm64
        return [(z,up(e),fn(z)) for z,e in zip(out,err)]

    def pair(self,tile,L,R,keys,verbose=False):
        left,right,mid=tile
        x=charges(left);y=charges(right)
        groups=defaultdict(dict)
        for (i,j),z in mid.items():
            assert x[i]+y[j]==0
            groups[x[i]][i,j]=z
        li=sorted({i for i,j in keys});rj=sorted({j for i,j in keys})
        v={k:F(0) for k in keys};e=v.copy()
        def side(layers,U,index,adj):
            d={i:[self.init(U[i])] for i in index}
            for layer in layers[:-1]:
                for i in index:d[i]=self.layer(d[i],layer,adj)
            return d
        a=side(left,L,li,True);b=side(right,R,rj,False)
        if verbose:print("prefix",psutil.Process().memory_info().rss,flush=True)
        for q,coupling in groups.items():
            u=sorted({i for i,j in coupling});w=sorted({j for i,j in coupling})
            X={i:self.layer(a[i],subset(left[-1],u),True) for i in li}
            Y={j:self.layer(b[j],subset(right[-1],w),False) for j in rj}
            for ij in keys:
                i,j=ij;A=X[i];B=Y[j]
                G=blocked_pair([p[0] for p in A],[p[0] for p in B],self.integer)
                matrix=[[coupling.get((ii,jj),F(0)) for jj in w] for ii in u]
                ca=combined_norms(B,matrix,self.integer)
                cb=combined_norms(A,list(zip(*matrix)),self.integer)
                z=F(0);t=sum(t[1]*c for t,c in zip(A,ca))+sum(t[1]*c for t,c in zip(B,cb))
                for h,ii in enumerate(u):
                    for g,jj in enumerate(w):
                        c=coupling.get((ii,jj))
                        if c is None:continue
                        _,ex,nx=A[h];_,ey,ny=B[g]
                        doterr=0 if self.integer else F("1e-12")*nx*ny+F("1e-100")
                        z+=c*(F(int(G[h,g]),GRID**2) if self.integer else F(float(G[h,g])))
                        t+=abs(c)*(ex*ey+doterr)+F(1,2**110)*(nx+ex)*(ny+ey)
                v[ij]+=z;e[ij]+=t
                del A,B,G
            if verbose:print("charge",q,len(u),len(w),int(psutil.Process().memory_info().peak_wset),flush=True)
            del X,Y
        return {k:(v[k],up(e[k])) for k in v}

def pilot():
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("tiles",nargs="+");p.add_argument("--integer",action="store_true")
    p.add_argument("--toy",action="store_true");p.add_argument("--verbose",action="store_true")
    args=p.parse_args()
    guard(1800)
    if args.toy:
        from control import Toy
        t=Toy({0:1,1:2,2:1},np.random.default_rng(123))
        mag=Magnetic(t);sec=Sector(t,1,-1)
        x=lifted(mag.embed(sec,np.ones(sec.shape[0])/4));y=x
    else:
        t=Tensor();mag=Magnetic(t);sec=Sector(t,0,1)
        x,y=choose(proposals(sec),dict(center="1",radius=".01"))
        x,y=refine_root(sec,mag,x,y)
    m=Wide(mag,args.integer)
    old=MPO(mag);tbl={**old.tiles,**tiles()}
    print("input",sec.shape,"integer",args.integer,flush=True)
    for label in args.tiles:
        start=time.monotonic()
        k=tuple(map(int,label))
        val,err=m.pair(tbl[k],[y],[x],[(0,0)],args.verbose)[0,0]
        print(label,float(val),float(err),"seconds",round(time.monotonic()-start,3),
              "peak",psutil.Process().memory_info().peak_wset,flush=True)
        if k in old.tiles and args.toy:
            v,e=old.pair(*k,y,x)
            assert abs(v-val)<=e+err
if __name__=="__main__":pilot()
