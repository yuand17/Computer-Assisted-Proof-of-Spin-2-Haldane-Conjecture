"""Independent all-entry comparison for physical run tiles through degree six.

Build each exact connected word sum by time-order shuffles, with no QR,
floating approximation or interpolation. Evaluate three Frobenius pairings
in Z[sqrt(6)]. The acceptance test uses only integers. Frozen candidate
tables are shared with the main certificate. Python 3, no third-party code.
"""
from split_guard import ROOT,DIGEST,B,L,K,mant
import sys,json
from itertools import combinations,product
from time import perf_counter
from functools import cache
from math import gcd,prod,comb,isqrt,factorial
from hashlib import sha256
if not __debug__:raise RuntimeError("Enable assertions")

@cache
def acts(letters):
    out=[]
    for a in range(5):
        h=a;v=1
        for t in letters:
            if t==1:v*=h-2
            if t==2:
                if h==4:v=0;break
                h+=1;v*=h
            if t==3:
                if not h:v=0;break
                v*=5-h;h-=1
        if v:out.append((5*a+h,v))
    return tuple(out)

def primitive(o):
    if not o:return 0,()
    g=gcd(*(a for s,a in o))
    if o[0][1]<0:g=-g
    return g,tuple((s,t//g) for s,t in o)

@cache
def inserts(n,m):
    # Old letters use 0,...,n-1. New letters use n,...,n+m-1.
    out=[]
    for positions in combinations(range(n+m),m):
        order=[];a=0;b=n
        for i in range(n+m):
            if i in positions:order.append(b);b+=1
            else:order.append(a);a+=1
        out.append(tuple(order))
    return out

@cache
def labels(m):
    coeff=(2*K.numerator,L,L//2,L//2)
    return [(w,tuple((0,1,3,2)[t] for t in w),prod(coeff[t] for t in w))
            for w in product(range(4),repeat=m)]

def exact(l,k):
    f=[()]
    ans=[]
    for i in range(l):
        final=i==l-1
        used={};core=[{} for _ in range(25)]
        for u,old in enumerate(f):
            n=len(old);maxm=k-n-(l-i-1)
            for m in range(maxm if final else 1,maxm+1):
                for x,y,p in labels(m):
                    if final:
                        r,state=primitive(acts(y))
                        if not r:continue
                    else:r=1
                    a=old+x
                    for order in inserts(n,m):
                        o=acts(tuple(a[t] for t in order if a[t]>0))
                        if not o:continue
                        if not final:
                            state=tuple(0 if t<n else y[t-n] for t in order)
                        v=used.setdefault(state,len(used))
                        for s,h in o:
                            d=core[s].setdefault(u,{})
                            d[v]=d.get(v,0)+h*p*r
        f=list(used)
        ans.append(core)
    end=[{} for _ in range(25)]
    for u,state in enumerate(f):
        for s,t in state:end[s][u]={0:t}
    ans.append(end)
    return ans

def approximate(data):
    x,y,middle=data
    ans=[]
    def width(layers):
        prev=1
        for n,m,links in layers:
            assert n==prev and 0<m<=200
            prev=m
        return prev
    a0,b0=width(x),width(y)
    for n,m,links in x:
        a=[{} for _ in range(25)]
        for u,s,v,r in links:
            assert 0<=u<n and 0<=v<m and 0<=s<25 and v not in a[s].get(u,{})
            a[s].setdefault(u,{})[v]=mant(r)
        ans.append(a)
    g={}
    for u,v,r in middle:
        assert 0<=u<a0 and 0<=v<b0 and v not in g.get(u,{})
        g.setdefault(u,{})[v]=mant(r)
    ans.append([g])
    for n,m,links in reversed(y):
        a=[{} for _ in range(25)]
        for u,s,v,r in links:
            assert 0<=u<n and 0<=v<m and 0<=s<25 and u not in a[s].get(v,{})
            a[s].setdefault(v,{})[u]=mant(r)
        ans.append(a)
    return ans,len(x)

def paired(a,pos):
    side={v:{v:1} for h in a[pos-1] for row in h.values() for v in row} if pos else {0:{0:1}}
    return a[:pos]+[[side]]+a[pos:]

def profile(q):
    n=[max(v for h in a for y in h.values() for v in y)+1 for a in q]
    m=[sum(len(y) for h in a for y in h.values()) for a in q]
    return n,m

def weight(s):
    # Return 12*r and 12*sqrt(r) as an integer and (integer,parity).
    h=comb(4,s%5)*12//comb(4,s//5)
    t=isqrt(12*h)
    if t*t==12*h:return h,t,0
    t=isqrt(2*h)
    assert 6*t*t==12*h
    return h,t,1

def update(x,y,F,out,r):
    # F[old left][old right]. First apply y^T then x.
    for i,row in x.items():
        if i not in F:continue
        middle={}
        for j,v in F[i].items():
            if j not in y:continue
            for t,w in y[j].items():
                middle[t]=middle.get(t,0)+v*w
        if not middle:continue
        for k,u in row.items():
            dest=out.setdefault(k,{})
            a=r*u
            for t,z in middle.items():
                dest[t]=dest.get(t,0)+a*z

def inner(a,b,mode):
    # exact tensor norm (0), approximate norm (1), cross term (2).
    val=[{0:{0:1}},{}]
    for x,y in zip(a,b,strict=True):
        nxt=[{},{}]
        for s,(u,v) in enumerate(zip(x,y,strict=True)):
            if not u or not v:continue
            w,t,p=weight(s) if len(x)>1 else (1,1,0)
            if mode<2:
                update(u,v,val[0],nxt[0],w if mode==0 else 1)
            else:
                update(u,v,val[0],nxt[p],t)
                update(u,v,val[1],nxt[1-p],(6 if p else 1)*t)
        val=nxt
    for r in val:assert not r or set(r)=={0} and set(r[0])=={0}
    return tuple(r[0][0] if r else 0 for r in val)

def positive(a,b):
    # a+b*sqrt(6) >= 0.
    if not b:return a>=0
    if b>0:return a>=0 or 6*b*b>=a*a
    return a>=0 and a*a>=6*b*b

def compare(l,k,data):
    t=perf_counter()
    a=exact(l,k)
    x,_=inner(a,a,0)
    b,pos=approximate(data)
    y,_=inner(b,b,1)
    u,v=inner(paired(a,pos),b,2)
    n=l+1
    d=L**k*factorial(k);f=B**(n+1)
    # Numerator of squared error over 12^n d^2 f^2.
    r=x*f*f+12**n*y*d*d-2*u*d*f
    s=-2*v*d*f
    den=12**n*(d*f)**2
    assert positive(r,s)
    e=0
    if r or s:
        while positive(den-r*4**(e+1),-s*4**(e+1)):
            e+=1
            assert e<=1000
        assert positive(den-r*4**e,-s*4**e)
    else:e=10000
    print(l,k,"bound 2^-",e,"seconds",round(perf_counter()-t,3),flush=True)
    assert e>=82
    return e

TABLE4="c83c73a8b8c3b894e06caa7e6f881cd7006f2c3df2408624d387cd27af6e71b2"
def lower():
    raw=(ROOT/"frozen_tables4.json").read_bytes()
    assert sha256(raw).hexdigest()==TABLE4
    src=json.loads(raw)
    names={f"{tag}{l}{k}" for tag in ("left","right","pair")
           for k in range(1,5 if tag=="pair" else 4) for l in range(1,k+1)}
    assert set(src)==names and len(names)==22
    for tag in sorted(names):
        if sys.argv[1:] and tag not in sys.argv[1:] and "--lower" not in sys.argv:continue
        l,k=map(int,tag[-2:])
        a,b,c=src[tag]
        assert len(a)+len(b)==l+1
        if tag.startswith("left"):assert not b and len(c)==1
        if tag.startswith("right"):assert not a and len(c)==1
        print(tag,end=" ",flush=True)
        assert compare(l,k,src[tag])>=(92 if tag.startswith("pair") else 95)

def main():
    lower()
    if "--lower" in sys.argv:return
    src={f"split{l}{k}.json":json.loads((ROOT/f"split{l}{k}.json").read_text())
         for k in (5,6) for l in range(1,k+1)}
    assert sha256(json.dumps(src,sort_keys=True,separators=(",",":")).encode()).hexdigest()==DIGEST
    for k in (5,6):
        for l in range(1,k+1):
            if not sys.argv[1:] or f"{l}{k}" in sys.argv[1:]:
                compare(l,k,src[f"split{l}{k}.json"])
if __name__=="__main__":main()
