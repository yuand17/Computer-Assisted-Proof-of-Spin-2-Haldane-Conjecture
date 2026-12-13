"""Rebuild full reduced transfer blocks and certify the omitted space.
The floating Cholesky step proposes a factor. The acceptance pass is integer.
"""
from engine import *
from middle import read_cols,GRID,ceil
import argparse
import os
import time
import resource

gpu=ct.CDLL(str(HERE/"libgram.so"))
gpu.gram.argtypes=[I,ptr,I,ct.c_int64,ptr,ptr,ptr]
gpu.gram.restype=None
cpu=ct.CDLL(str(HERE/"libdeflate.so"))
cpu.subtract.argtypes=[I,I,I,ptr,ptr,ptr,ptr,ptr]
cpu.subtract.restype=None
D=1<<26
TARGET=ceil(Q(".844")**2,D**2)
CENTER=371<<42


def gram(q,sign,ref=False,full=False):
    n=len(q)
    t=(D**2+(1<<43) if full else CENTER) if sign else TARGET
    assert abs(sign)<=1 and q.shape==(n,n) and q.dtype==np.int32
    if sign:
        assert all(np.array_equal(q[i:i+512],q[:,i:i+512].T) for i in range(0,n,512))
    rows=np.empty(n,np.uint64)
    mem=np.empty(2,np.uint64)
    h=np.zeros_like(q) if ref else None
    gpu.gram(n,addr(q),sign,t,addr(rows),addr(h) if ref else None,addr(mem))
    total=sum(map(int,rows))
    if ref:
        x=q.astype(object)
        y=h.astype(object)
        r=y@y.T-(sign*D*x if sign else -(x@x.T))-np.eye(n,dtype=object)*t
        assert tot_rows(r)==rows.tolist()
    return Q(bound(total),1<<38),max(map(int,mem))


def tot_rows(r):
    return [sum(((abs(x)+16383)>>14)**2 for x in row) for row in r]


def check_gpu():
    rng=np.random.default_rng(7013)
    for n in (1,37,129):
        z=rng.integers(-1000000,1000000,size=(n,n),dtype=np.int32)
        for sign in (0,1,-1):
            gram(z if not sign else z+z.T,sign,True)
    print("GPU integer row sums agree with Python integer products for 9 test matrices",flush=True)


def deflate(t,J,V,sym):
    n=len(t)
    k=0 if J is None else J.shape[1]
    if k:
        for p in (J,V):
            assert p.dtype==np.int64 and p.shape==(n,k)
            assert max(abs(int(p.min())),int(p.max()))<=1<<26
    q=np.empty((n,n),np.int32)
    sq=np.empty(n,np.uint64)
    cpu.subtract(n,k,int(sym),addr(t),addr(J) if k else None,addr(V) if k else None,addr(q),addr(sq))
    # t is within 2^-50 per entry. sq upper-rounds absolute entries.
    f=Q(bound(sum(map(int,sq))),D)+Q(n,1<<50)
    return q,f


def head(engine,base,scratch,s,e):
    n=engine.dims[s,e]
    angle=read(base/ROOT/"workers/energy/frozen_heads.json")
    vals=list(map(Q,angle["centers"][f"{s}:{e}"]))
    k=len(vals)
    out={"J":s,"parity":e,"n":n,"k":k}
    if not k:
        return None,None,out
    path=scratch/"energy"/f"ordinary_s{s}_e{e}.npz"
    with np.load(path,allow_pickle=False) as a:
        u,v=a["U"].copy(),a["V"].copy()
    for x in (u,v):
        assert x.dtype==np.int64 and x.shape==(n,k)
    assert np.max(u)<=1<<45 and np.min(u)>=-(1<<45)
    x=Mat(limbs(u.astype(object)<<(F-45)))
    g,cost=x.pairing(x)
    f=up(sqrtup(Q(sum(y*y for y in (g-U*np.eye(k,dtype=object)).flat),U*U))+cost)
    assert f<Q(".05")
    X=engine.expand(s,e,x)
    def residual(adj):
        z=linear([(1,engine.T(s,X,adj)),(-1,X.scale_columns(vals))])
        return up(z.norm+z.e)
    right,left=residual(False),residual(True)
    vf=sqrtup(Q(sum(x*x for x in v.astype(object).flat),1<<50))
    assert right<Q("1e-8") and left<Q(".009") and vf<6
    out["head"]={"gram":f,"right":right,"left":left,"vf":vf}
    out["proposal"]=hashlib.sha256(path.read_bytes()).hexdigest()
    return np.ascontiguousarray((u+(1<<19))>>20),np.ascontiguousarray(v),out


def ordinary(engine,base,scratch,s,e):
    start=time.perf_counter()
    n=engine.dims[s,e]
    print("ordinary",engine.dim,s,e,n,flush=True)
    if engine.large:
        j,v,answer=head(engine,base,scratch,s,e)
        if not n:
            return answer
    else:
        y,lam,z,digest=read_cols(scratch,s,e,n)
        j=v=None
        if len(lam):
            # J,D in 2^-25 units, with exact dyadic ties rounded upwards.
            j=np.ascontiguousarray((y+(1<<36))>>37)
            v=np.ascontiguousarray(((y.astype(object)*lam.astype(object)+(1<<98))>>99).astype(np.int64))
        answer={"proposal":digest,"d":n,"r":len(lam)}
    t=engine.dense(s,e)
    if not engine.large:
        # An independent bound on the full T, before using any approximate
        # eigenvectors, removes any possible dependence on polar estimates.
        unprojected,_=deflate(t,None,None,True)
        upper=max(gram(unprojected,sg,full=True)[0] for sg in (-1,1))+Q(n,D)+Q(513,512)
        assert upper<Q("1.011")
        answer["full_operator_bound"]=upper
        del unprojected
    q,f=deflate(t,j,v,not engine.large)
    del t
    print("assembled",round(time.perf_counter()-start,2),"Frobenius <=",float(f),flush=True)
    if engine.large:
        err,mem=gram(q.T.copy(),0)
        answer.update(gram_res=err,transfer_fn=f)
        vf=answer.get("head",{}).get("vf",0)
        cap=sqrtup(Q(TARGET,1<<52)+err)+n*(Q(1,1<<27)+Q(120,1<<48))+sqrtup(n*answer["k"])*vf/D
        assert cap<Q(".845"),float(cap)
        answer["q"]=up(cap)
    else:
        errors=[]
        for sign in (-1,1):
            err,mem=gram(q,sign)
            # Include T grid errors and the extra 26-bit rounding of the
            # symmetrically deflated matrix. J and D errors are separate.
            errors.append(ceil(err+Q(n,D),1<<50))
        assert max(errors)*1000<1<<50
        answer.update(ll=errors,tt=ceil(f))
        cap=Q(371,1024)+Q(max(errors),1<<50)
    answer["measured_gpu_alloc_bytes"]=mem
    print("Gram",float(cap),"GPU arrays",mem,"seconds",round(time.perf_counter()-start,2),
          "max KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    return answer


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("base",type=Path)
    p.add_argument("scratch",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--one",nargs=3,type=int)
    opt=p.parse_args()
    print("start PID",os.getpid(),os.getenv("CUDA_VISIBLE_DEVICES"),time.ctime(),flush=True)
    opt.out.mkdir(exist_ok=False)
    test();check_gpu()
    for dim in (1573,988):
        if opt.one and dim!=opt.one[0]:
            continue
        en=Engine(opt.base,dim)
        result={}
        for (s,e),n in sorted(en.dims.items(),key=lambda kv:-kv[1]):
            if opt.one and opt.one[1:]!=[s,e] or dim==988 and not n:
                continue
            data=ordinary(en,opt.base,opt.scratch,s,e)
            result[f"{s}:{e}"]=data
            with (opt.out/f"{dim}_{s}_{e}.json").open('x') as f:
                json.dump(data,f,default=str)
        assert len(result)==(1 if opt.one else (42 if dim==1573 else 37))
        with (opt.out/f"blocks{dim}.json").open("x") as f:
            json.dump({"blocks":result},f,indent=1,default=str)
    print("PASS all specified Gram checks",flush=True)

