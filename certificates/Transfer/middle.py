"""D988 raw contractions. The full doubled space is represented by ordered spin pairs.
Each term is projected directly from physical spin matrices in reduced.py.
"""
from engine import *
import time

GRID=1<<62


def ceil(q,grid=GRID):
    return -((-q*grid)//1)


def round_pair(rec,key,a,e):
    out=(a+(1<<(F-63)))>>(F-62)
    rec[key]=out.tolist() if key=="H" else out.reshape(-1).tolist()
    rec[key+"_e"]=ceil(e)+(bound(a.size)+1)//2


def read_cols(scratch,s,e,n):
    path=scratch/"relay"/f"s{s}e{e}.npz"
    with np.load(path,allow_pickle=False) as f:
        # Floating numbers are arbitrary proposed columns. Only the resulting
        # integers below enter the certified calculation.
        def toint(name):
            v=f[name]
            assert v.dtype==np.float64 and np.isfinite(v).all()
            return np.rint(np.clip(v,-1,1)*GRID).astype(np.int64)
        y,lam,z=map(toint,("X","lam","Z"))
    r=len(lam)
    h=z.shape[1]
    assert y.shape==(n,r) and lam.shape==(r,) and z.shape==(n,h)
    assert h<=r<=min(n,300)
    assert all((100*abs(int(a))>42*GRID)==(i<h) for i,a in enumerate(lam))
    return y,lam,z,hashlib.sha256(path.read_bytes()).hexdigest()


def mat62(a):
    assert a.dtype==np.int64
    # Signed 64-bit integers multiplied by 2^48, without losing high bits.
    out=np.empty((*a.shape,2),np.int64)
    out[...,1]=a>>16
    out[...,0].view(np.uint64)[...]=(a.view(np.uint64)&65535).astype(np.uint64)<<48
    return Mat(out)


def terms(engine,s,x):
    # Split each path into two halves before taking the diagonal. Preserve
    # the order of neighbouring interactions, including both transposes.
    cl={};cr={}
    def half(side,word):
        cache=cl if side else cr
        if not word:
            return x
        if word not in cache:
            cache[word]=engine.op(half(side,word[:-1]),word[-1],side)
        return cache[word]
    def diag(l):
        v=np.zeros((x.w,1),dtype=object)
        err=Q(0)
        for path,c in recipes(False,s,l,2):
            a=half(True,path[:1])
            b=half(False,path[1:][::-1])
            p,r=a.pairing(b,True)
            v+=2*c*p
            err+=2*Q(abs(c),U)*r
        err+=2*Q(1<<23,U)*(1+x.norm+x.e)**2+Q(bound(v.size),U)
        return v>>F,up(err)
    t=half(False,((s,s,0),))
    b=linear((Q(c,U),half(False,path[::-1])) for path,c in recipes(False,s,1,1))
    b.e+=up(Q(1<<23,U)*(1+x.norm+x.e))
    V=diag(1)
    W=diag(2)
    return t,b,V,W


def measure(engine,scratch,s,e):
    t0=time.monotonic()
    n=engine.dims[s,e]
    y,lam,z,sha=read_cols(scratch,s,e,n)
    r,h=y.shape[1],z.shape[1]
    answer=dict(v=[s,e],d=n,r=r,h=h,gram=0,res=0,proposal=sha,
                tensor="a952ac19db2f40c2b0ed5a11bdb2317a8f8b6cbf5cb170d42828f478b4035a9a")
    if not r:
        return answer
    values=[Q(int(x),GRID) for x in lam]
    answer["lambda"]=lam.tolist()
    y0=mat62(y)
    gram,fee=y0.pairing(y0)
    gram=gram-U*np.eye(r,dtype=object)
    answer["gram"]=ceil(sqrtup(Q(sum(u*u for u in gram.flat),U*U))+fee)
    assert answer["gram"]*10**10<GRID
    x=engine.expand(s,e,y0)
    # Process independently in batches. Sums of batch radii bound the
    # whole Frobenius error without any independence assumption.
    store=[]
    for a in range(0,r,16):
        end=min(a+16,r)
        xx=Mat(x.a[:,a:end].copy(),x.e)
        tx,b,V,W=terms(engine,s,xx)
        res=linear([(1,tx),(-1,xx.scale_columns(values[a:end]))])
        store.append((b,V,W,res.norm+res.e))
        print("batch",s,e,a,end,r,"seconds",round(time.monotonic()-t0,3),flush=True)
    # Disjoint columns, Euclidean sum of residual upper bounds.
    answer["res"]=ceil(sqrtup(sum(d*d for _,_,_,d in store)))
    assert 2*answer["res"]*10**10<GRID
    b=Mat(np.concatenate([w[0].a for w in store],axis=1),
          sqrtup(sum(w[0].e**2 for w in store)))
    for i,key in [(1,"V"),(2,"W")]:
        round_pair(answer,key,np.concatenate([w[i][0] for w in store],axis=0),
                   sqrtup(sum(w[i][1]**2 for w in store)))
    H,err=x.pairing(b)
    round_pair(answer,"H",H,err)
    round_pair(answer,"M",*b.pairing(b,True))
    if h:
        zz=engine.expand(s,e,mat62(z))
        answer["z"]=ceil(zz.norm+zz.e)
        proj,fee=x.pairing(zz)
        answer["proj"]=ceil(sqrtup(Q(sum(u*u for u in proj.flat),U**2))+fee)
        defect=linear([(1,b.take(h)),(-1,zz.scale_columns(values[:h])),(1,engine.T(s,zz))])
        round_pair(answer,"C",*zz.pairing(linear([(1,defect),(1,b.take(h))]),True))
        # Exact 110-bit approximation to Y H[:, :h] and its error.
        raw=limbs(H[:,:h])
        center=np.zeros((x.n,h,2),np.int64)
        lib.mix(x.n,r,h,addr(x.a),addr(raw),addr(center))
        hn=raw_norm(raw)[0]
        yH=Mat(center,x.e*(hn+err)+x.norm*err+Q(r*bound(x.n*h),U))
        du=linear([(1,defect),(-1,yH)])
        answer["dual"]=ceil(du.norm+du.e)
    return answer

