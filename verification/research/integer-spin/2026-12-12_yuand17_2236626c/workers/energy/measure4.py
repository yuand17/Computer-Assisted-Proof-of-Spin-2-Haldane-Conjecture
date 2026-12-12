"""Measure 384-site exterior roots at orders three and four. No spectral assumptions.

Each accepted center is an exact dyadic magnetic contraction. Krylov solves are
only used to propose leading vectors and two orders of responses.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse,sys,time,os,gc,json
import psutil,numpy as np
from scipy.sparse.linalg import LinearOperator,gmres
from core import HERE,SHA,Tensor,Sector,jwrite,up
from magnetic import Magnetic,combine,scale,norm,norm_linear,dot
from jets import proposals,choose
from tile_ops import MPO,lifted
from contours import split
from rational import assess

def td(x,mag,adj):
    # For identity physical insertion no coefficient rounding is needed.
    z,e,n=x
    y=mag.apply(z,adj=adj)
    a=F("3e-21")
    err=F(3,2)*e+5*a*(5*n+4)
    return lifted(y,up(err))

def numeric_solve(op,a,x,y,f,rtol):
    w=LinearOperator(op.shape,matvec=lambda z:float(a)*z-op@z+x*((y@z)/(y@x)),dtype=float)
    u,code=gmres(w,f,restart=100,maxiter=12,rtol=rtol,atol=0.)
    assert code==0 and np.linalg.norm(u)<50
    return u

def center(*terms):
    return combine(*(z[0] if c==1 else scale(c,z[0]) for c,z in terms if c))

def residual(*terms):
    raw=norm_linear(*[(c,z[0]) for c,z in terms])
    return up(raw+sum(abs(c)*z[1] for c,z in terms))

def scalar(y,x):
    return (dot(y[0],x[0]),up(y[2]*x[1]+x[2]*y[1]+x[1]*y[1]))

def refine_root(sec,mag,x,y):
    X=lifted(mag.embed(sec,x));Y=lifted(mag.embed(sec,y))
    tx=td(X,mag,False);ty=td(Y,mag,True)
    a=dot(Y[0],tx[0])/dot(Y[0],X[0])
    rx=center((1,tx),(-a,X));ry=center((1,ty),(-a,Y))
    dx=numeric_solve(sec,a,x,y,mag.extract(sec,rx),1.e-8)
    dy=numeric_solve(sec.T,a,y,x,mag.extract(sec,ry),1.e-8)
    # Directly represent angular x+dx as the sum of two binary64 vectors.
    return (lifted(combine(X[0],mag.embed(sec,dx)),F("6e-21")),
            lifted(combine(Y[0],mag.embed(sec,dy)),F("6e-21")))

def calc(sec,mag,mpo,vecs,loc,old):
    start=time.monotonic()
    def tick(label):print(label,"sec",round(time.monotonic()-start,2),flush=True)
    xd,yd=choose(vecs,loc)
    X,Y=refine_root(sec,mag,xd,yd)
    TX=td(X,mag,False);TY=td(Y,mag,True)
    a=dot(Y[0],TX[0])/dot(Y[0],X[0]);b=old[1][0];c=old[2][0]
    tick("base")
    def side(x,tx,d,e,adj):
        op=sec.T if adj else sec
        bx=mpo.action(1,1,x,adj)
        f=((1/a,bx),(-b,x))
        u0=numeric_solve(op,a,d,e,mag.extract(sec,center(*f)),1e-12)
        u=lifted(mag.embed(sec,u0));tu=td(u,mag,adj)
        r=center(*f,(-a,u),(1,tu))
        du=numeric_solve(op,a,d,e,mag.extract(sec,r),1e-8)
        u=lifted(combine(u[0],mag.embed(sec,du)),F("6e-21"))
        tu=td(u,mag,adj)
        v=mpo.action(1,2,x,adj);w=mpo.action(2,2,x,adj)
        bu=mpo.action(1,1,u,adj)
        f2=((1/a,bu),(-b,u),(1/a,v),(1/a**2,w),(-b/a**2,bx),(-c,x))
        z0=numeric_solve(op,a,d,e,mag.extract(sec,center(*f2)),1e-9)
        z=lifted(mag.embed(sec,z0));tz=td(z,mag,adj)
        res=[residual((1,tx),(-a,x)),
             residual(*f,(-a,u),(1,tu)),
             residual(*f2,(-a,z),(1,tz))]
        data=dict(res=res,norms=[up(h[2]+h[1]) for h in (x,u,z)])
        G={"I":[x,u,z],"T":[tx,tu,tz],"11":[bx,bu],"12":[v],"22":[w]}
        tick(("left" if adj else "right")+" residuals "+str(list(map(float,res))))
        return G,data
    L,left=side(Y,TY,yd,xd,True);R,right=side(X,TX,xd,yd,False)
    pairs={}
    for k in range(5):
        for ell in range(1,k+1) if k else ("I","T"):
            name=str(ell)+str(k) if k else ell
            for i in range(3):
                for j in range(3):
                    if i+j+k>4:continue
                    if name in R and j<len(R[name]):z=scalar(L["I"][i],R[name][j])
                    elif name in L and i<len(L[name]):z=scalar(L[name][i],R["I"][j])
                    else:z=mpo.pair(ell,k,L["I"][i],R["I"][j])
                    pairs[f"{i}{j}:{name}"]=z
            tick(name)
    return dict(a=a,b=b,c=c,pairs=pairs,left=left,right=right)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("modes",nargs="+")
    p.add_argument("--output",default="measured4.json")
    p.add_argument("--resume",action="store_true")
    args=p.parse_args()
    assert __debug__
    assert all(os.environ[k]=="1" for k in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"))
    path=HERE/args.output
    assert path.resolve().parent==HERE
    print("pid",os.getpid(),"cpu",psutil.cpu_percent(.4),"available",psutil.virtual_memory().available,flush=True)
    blocks=json.loads((HERE/"blocks.json").read_text())["blocks"]
    jets=json.loads((HERE/"jets.json").read_text())["records"]
    out={}
    if path.exists() and args.resume:out=json.loads(path.read_text())
    st=time.monotonic();t=Tensor()
    assert max(t.norms)<F(3,2)
    mag=Magnetic(t);mpo=MPO(mag)
    cache={}
    print("setup",round(time.monotonic()-st,2),flush=True)
    for label in args.modes:
        if label in out:continue
        s,sign,index=map(int,label.split(":"))
        name=f"{s}:{sign}"
        assert psutil.virtual_memory().available>5*2**30
        block=blocks[name]
        loc=next(z for z in split(block)["heads"] if z["index"]==index)
        old=assess(jets[label]["measured"],loc)["jet"]
        t0=time.monotonic();print("start",label,flush=True)
        sec=Sector(t,s,sign)
        if name not in cache:cache[name]=proposals(sec)
        values=calc(sec,mag,mpo,cache[name],loc,old)
        out[label]=dict(sha=SHA,values=values,elapsed=round(time.monotonic()-t0,3),
                        peak_bytes=int(psutil.Process().memory_info().peak_wset) if sys.platform=="win32" else None)
        jwrite(path,out)
        print("saved",label,out[label]["elapsed"],out[label]["peak_bytes"],flush=True)
        gc.collect()
if __name__=="__main__":main()
