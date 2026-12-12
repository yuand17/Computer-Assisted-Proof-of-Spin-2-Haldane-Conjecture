"""Independent short-ring certificate. Only uses the original trial tensor,
the magnetic recurrence, and local integer matrix enclosures.

Run python -B short_rings.py with single-thread numerical libraries.
"""
import json,os,psutil,hashlib,time
from pathlib import Path
from itertools import product
from functools import cache
from magnetic import valid,js,adj,loop,sq,channel,h
from short_box import Q,U,Box,upper,exact,radical,np,isqrt
if not __debug__:raise RuntimeError("enable assertions")
K=Q("4.76124821542906")
HERE=Path(__file__).resolve().parent
PATH=HERE.parent.parent/"checks"/"p111_36.json"
SHA="b3f692ac5acf3d5f166ab1f944e1dd66daff2c23f84f9aa4c46ae0ce1014dbc1"

@cache
def f(s,t):
    return Q(sum((1 if a else 2)*abs(h(t,s,a,s)) for a in range(-1,2)),2)
def load():
    buf=PATH.read_bytes()
    assert hashlib.sha256(buf).hexdigest()==SHA
    obj=json.loads(buf)
    sites=[(int(k),a) for k,n in obj['d'].items() for a in range(n)]
    assert sum(2*i+1 for i,a in sites)==111
    b={}
    for (i,a),(j,c) in product(sites,repeat=2):
        if not valid(i,j,2):continue
        z=obj['b'][f"{min(i,j)}.{max(i,j)}"]
        b[i,a,j,c]=z[a][c] if i<=j else (-1)**(i+j)*z[c][a]
        assert type(b[i,a,j,c])==int
    assert all(v==(-1)**(i+j)*b[j,c,i,a] for (i,a,j,c),v in b.items())
    return sites,b

def basis(sites):
    sectors={}
    for s in range(max(2*i for i,_ in sites)+1):
        for e in (1,-1):
            labels={}
            for (i,a),(j,c) in product(sites,repeat=2):
                if (i,a)<(j,c) or not valid(i,j,s):continue
                if (i,a)==(j,c) and e!=(-1)**s:continue
                labels[i,a,j,c]=len(labels)
            if labels:sectors[s,e]=labels
    assert sum((2*s+1)*len(m) for (s,e),m in sectors.items())==sum(2*i+1 for i,a in sites)**2
    return sectors
def transfers(M,b):
    T={}
    @cache
    def c(s,i,j,k,l,d):
        return channel(s,i,j,k,l)*d
    for (s,e),labels in M.items():
        n=len(labels)
        vals=np.empty((n,n),object)
        for (i,a,j,g),r in labels.items():
            size=1+int((i,a)!=(j,g))
            for (k,u,l,v),t in labels.items():
                w=(k,u)!=(l,v)
                d=Q(size,1+w)
                y=0
                if (i,a,k,u) in b and (j,g,l,v) in b:
                    h1=Q(b[i,a,k,u]*b[j,g,l,v],1<<96)
                    y+=radical(sq(h1)*c(s,i,j,k,l,d))
                if w and (i,a,l,v) in b and (j,g,k,u) in b:
                    h2=Q(b[i,a,l,v]*b[j,g,k,u],1<<96)
                    y+=e*(-1)**(k+l-s)*radical(sq(h2)*c(s,i,j,l,k,d))
                vals[r,t]=y
        # The two endpoint roundings need not occur in the same order.
        assert np.amax(abs(vals-vals.T))<=4
        T[s,e]=Box.start(vals,2*n)
    return T
def generators(M):
    J={};edges={p:[] for p in M}
    for p,q in product(M,repeat=2):
        s,e=p;t,w=q
        if e!=-w or not adj(s,t):continue
        hits=[]
        for key,r in M[p].items():
            i,a,j,g=key
            if key in M[q]:
                b=js(i,j,s,t)
                if b:hits.append((r,M[q][key],radical(b)))
        if hits:
            r,c,y=zip(*hits)
            assert len(r)==len(set(r))==len(set(c))
            J[p,q]=(np.array(r),np.array(c),Box.start([[a] for a in y],upper(len(r))),len(M[p]))
            edges[p].append(q)
    return J,edges
def tiles(M,T):
    J,edges=generators(M)
    G={(p,q):T[q].left(J[p,q])-T[p].T.left(J[q,p]).T for p,q in J}
    B={};V={};W={}
    for p in M:
        s=p[0]
        b=T[p].scale(0)
        for q in edges[p]:
            b=b+(G[p,q]@G[q,p]).scale(f(s,q[0]))
        B[p]=b
    for p,labels in M.items():
        s=p[0]
        cas=[exact(Q(i*(i+1)+j*(j+1),4)-Q(s*(s+1),8)-3) for i,_,j,_ in labels]
        v=B[p].product(Box.start([[x+y for x in cas] for y in cas]),False)
        w=T[p].scale(0)
        for q in edges[p]:
            t=q[0]
            v=v-B[q].left(J[p,q]).T.left(J[p,q]).T.scale(f(s,t))
            middle=B[p].left(J[q,p]).scale(f(s,t))
            for a in edges[q]:
                for b in edges[p]:
                    if (a,b) not in J:continue
                    coef=loop(s,t,a[0],b[0],s)
                    if not coef:continue
                    middle=middle-(G[q,a]@G[b,p].left(J[a,b])).scale(coef)
            w=w+G[p,q]@middle
        V[p]=v
        W[p]=w+w.T
    return B,V,W

def contractions(x,b,v,w,lengths):
    xx=x@x
    y=b+xx.scale(K)
    v=v+(b+y).scale(K)
    z=b@x
    w=w+(z+z.T).scale(2*K)+(xx@x).scale(2*K*K)
    @cache
    def powr(k):
        if k==1:return x
        if k==2:return xx
        a=k//2
        return powr(a)@powr(k-a)
    @cache
    def insert(k):
        if k==1:return y
        a=k//2
        z=insert(a)@powr(k-a)
        ans=z+z.T
        if k%2:ans=ans+(powr(a)@y)@powr(a)
        return ans
    terms={}
    for n in lengths:
        norm=powr(n).trace()
        first=y.dot(powr(n-2))
        c1=v.dot(powr(n-2))
        c2=w.dot(powr(n-3))
        c3=y.dot(insert(n-3))
        terms[n]=[norm,tuple(n*x for x in first),tuple(n*(a+b+c) for a,b,c in zip(c1,c2,c3))]
    powr.cache_clear();insert.cache_clear()
    return terms
def enclose(M,T,lengths):
    B,V,W=tiles(M,T)
    acc={n:[[0,0] for _ in range(3)] for n in lengths}
    for p in M:
        assert psutil.virtual_memory().available>2*2**30
        sub=contractions(T[p],B[p],V[p],W[p],lengths)
        for n in lengths:
            for i,(u,v) in enumerate(sub[n]):
                acc[n][i][0]+=u*(2*p[0]+1)
                acc[n][i][1]+=v*(2*p[0]+1)
    return acc

def finish(acc):
    den=10**14
    low=lambda x:Q(x*den//1,den)
    high=lambda x:-low(-x)
    step={0:K-Q("4.795"),1:K-Q("4.7948446")}
    out={}
    for n,((u,v),(a,b),(c,d)) in sorted(acc.items()):
        assert 0<u<=v and a<=b<0 and 0<c<=d
        l=low(Q(a,u));r=high(Q(b,v))
        var=high(Q(d,u)-Q(b,v)**2)
        assert l<=r<0 and 0<var*n*n<1
        t=1-var*n*n
        w=Q(isqrt(t.numerator*den**2//t.denominator),den)
        assert 0<w*w<=t
        bottom=l-(1-w)/n
        rec={"mean":[str(l),str(r)],"variance_upper":str(var),"root_lower":str(w),
             "floor":str(bottom),"outer_numerators":acc[n]}
        for typ in (0,1):
            if typ==0 and n in (22,26,30,34):continue
            margin=1+w-n*(r-n*step[typ])
            assert margin>0,(n,typ,margin)
            rec[f"margin_{typ}"]=str(low(margin))
            step[typ]=max(step[typ],bottom/n)
        if n==36:assert bottom>=Q("-.08133675165")
        if n==38:assert bottom>Q("-.083233127")
        out[n]=rec
    return out

if __name__=="__main__":
    start=time.perf_counter()
    assert all(os.environ.get(k)=='1' for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'))
    sites,b=load()
    out={"pid":os.getpid(),"available":psutil.virtual_memory().available,"sha":SHA,"moment_denominator":U**2}
    assert out['available']>3*2**30
    M=basis(sites)
    out["sector_order"]=[[s,e,len(v)] for (s,e),v in M.items()]
    T=transfers(M,b)
    out["built_seconds"]=time.perf_counter()-start
    out["results"]=finish(enclose(M,T,range(12,40,2)))
    out["total_seconds"]=time.perf_counter()-start
    out["peak"]=getattr(psutil.Process().memory_info(),"peak_wset",None)
    print(json.dumps(out,indent=2))
