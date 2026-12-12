"""Measure exterior-root transfer derivatives using exact integer-limb residuals.

One CPU thread. Recreates no files in previous research rounds. Do not use -O.
"""
from fractions import Fraction as F
from math import ceil
import json,time,os,sys,platform,argparse,gc
from pathlib import Path
import numpy as np
import scipy,psutil
from scipy.sparse.linalg import eigs,gmres,LinearOperator
from core import HERE,SHA,Tensor,Sector,jwrite,clean
from contours import split
from magnetic import Magnetic,norm,norm_linear,dot,combine,scale
from rational import assess,contribution

def proposals(sec):
    cols=[]
    for op in [sec,sec.T]:
        val,v=eigs(op,k=14,which="LM",tol=1e-14,maxiter=1500,
                   v0=np.random.default_rng(1113).normal(size=sec.shape[0]))
        cols.append((val,v))
    return cols

def choose(cols,location):
    a=float(location["center"])
    out=[]
    for val,v in cols:
        i=np.argmin(abs(val-a))
        assert abs(val[i]-a)<1e-8
        h=v[:,i].real.copy()
        h/=np.linalg.norm(h)
        out.append(h)
    if out[0]@out[1]<0:out[1]*=-1
    return out

def solve(T,a,x,y,f):
    # Approximate projected solve only, with a stabilizing shift on the head.
    op=LinearOperator(T.shape,matvec=lambda t:a*t-T@t+x*((y@t)/(y@x)),dtype=float)
    u,info=gmres(op,f,restart=96,maxiter=12,rtol=1e-9,atol=0.)
    assert info==0 and np.linalg.norm(u)<90
    return u

def refined(sec,mag,x,y):
    X=mag.embed(sec,x);Y=mag.embed(sec,y)
    tx=mag.apply(X);ty=mag.apply(Y,adj=True)
    a=dot(Y,tx)/dot(Y,X)
    # One compensated residual correction suppresses proposal errors.
    rx=combine(tx,scale(-a,X))
    ry=combine(ty,scale(-a,Y))
    dx=solve(sec,float(a),x,y,mag.extract(sec,rx))
    dy=solve(sec.T,float(a),y,x,mag.extract(sec,ry))
    return x+dx,y+dy

def measure(sec,mag,cols,loc,refine=False):
    clock=time.monotonic()
    def timer(label):print(" ",label,round(time.monotonic()-clock,2),flush=True)
    x,y=choose(cols,loc)
    if refine:
        x,y=refined(sec,mag,x,y);timer("refined")
    X=mag.embed(sec,x);Y=mag.embed(sec,y)
    tx,ty,bx,by,V,W=mag.tiles(X,Y,timer)
    d=dot(Y,X);ytx=dot(Y,tx)
    a=ytx/d;ybx=dot(Y,bx);b=ybx/(a*d)
    m=dict(d=d,nx=norm(X),ny=norm(Y),ytx=ytx,ybx=ybx,
           rx=norm_linear((a,X),(-1,tx)),ry=norm_linear((a,Y),(-1,ty)),
           nbx=norm(bx),nby=norm(by),v=V,w=W)
    print("  a,b and raw residuals",float(a),float(b),float(m["rx"]),float(m["ry"]),flush=True)
    del tx,ty
    f=mag.extract(sec,bx)/float(a)-float(b)*x
    g=mag.extract(sec,by)/float(a)-float(b)*y
    u=solve(sec,float(a),x,y,f)
    v=solve(sec.T,float(a),y,x,g)
    timer("responses")
    U=mag.embed(sec,u);R=mag.embed(sec,v)
    tu=mag.apply(U);tv=mag.apply(R,adj=True)
    m.update(nu=norm(U),nv=norm(R),byu=dot(by,U),yu=dot(Y,U),vbx=dot(R,bx),
             vx=dot(R,X),vu=dot(R,U),vtu=dot(R,tu),
             ru=norm_linear((1/a,bx),(-b,X),(-a,U),(1,tu)),
             rv=norm_linear((1/a,by),(-b,Y),(-a,R),(1,tv)))
    timer("response residuals")
    return m

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--blocks",nargs="+",default=["0:1","1:-1","1:1","2:1","2:-1","0:-1","3:-1","3:1"])
    p.add_argument("--output",default="jets.json")
    p.add_argument("--indices",nargs="+",type=int)
    p.add_argument("--resume",action="store_true")
    args=p.parse_args()
    assert __debug__
    assert all(os.environ[k]=="1" for k in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"))
    path=HERE/args.output
    assert path.resolve().parent==HERE
    print("pid",os.getpid(),"cpu",psutil.cpu_percent(interval=.4),"available",psutil.virtual_memory().available,flush=True)
    t=Tensor();m=Magnetic(t)
    assert max(t.norms)<F("1.5")
    data=json.loads((HERE/"blocks.json").read_text())
    assert data['tensor']==clean(t.report())
    out=dict(records={},python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__)
    if path.exists() and args.resume:
        out=json.loads(path.read_text())
    for name in args.blocks:
        s,sign=map(int,name.split(":"))
        block=data["blocks"][name]
        sec=Sector(t,s,sign)
        assert block["n"]==sec.shape[0]
        cols=None
        for loc in split(block)["heads"]:
            label=f"{name}:{loc['index']}"
            if args.indices is not None and loc["index"] not in args.indices:continue
            if label in out["records"]:continue
            print("start",label,flush=True)
            assert psutil.virtual_memory().available>3*2**30
            time0=time.monotonic()
            if cols is None:cols=proposals(sec)
            measured=measure(sec,m,cols,loc,refine=(label=="0:1:0"))
            cert=assess(measured,loc)
            bounds=contribution(cert["jet"],2*s+1)
            print("  jet",[(float(a),float(b)) for a,b in cert["jet"]],"moments",[(float(a),float(b)) for a,b in bounds],flush=True)
            out["records"][label]=dict(sha=SHA,measured=measured,seconds=round(time.monotonic()-time0,3),
                    peak_working_set=int(psutil.Process().memory_info().peak_wset) if sys.platform=="win32" else None)
            jwrite(path,out);gc.collect()
if __name__=="__main__":main()
