"""Integer cone witnesses for the exact symmetric periodic D988 tensor.

The three tests concern T, the absolute bond and the squared bond. Binary64
iterates propose integer order units and changes of basis only.
"""
from pathlib import Path
from time import perf_counter
from hashlib import sha256
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb,isqrt,prod,lcm
import numpy as np
import json,psutil,os
from stationary_recheck import form,one
if not __debug__:raise RuntimeError("Enable assertions")
src=Path(__file__).resolve().parents[2]/"checks"/"b988.json"
digest="a952ac19db2f40c2b0ed5a11bdb2317a8f8b6cbf5cb170d42828f478b4035a9a"
H=10**14;K=476124821542906
D=2**160
clock=perf_counter()
c=cache(one)

def show(*args):print(round(perf_counter()-clock,3),*args,flush=True)

def legs():
    data=src.read_bytes()
    assert sha256(data).hexdigest()==digest
    a=json.loads(data)
    d={int(i):int(v) for i,v in a["d"].items()}
    b={}
    for p,u in a["b"].items():
        i,j=map(int,p.split("."))
        assert i<=j and abs(i-j)<=2<=i+j
        z=np.array(u,dtype=object)
        assert z.shape==(d[i],d[j]) and all(isinstance(x,int) for x in z.flat)
        b[i,j]=z
        if i==j:assert np.array_equal(z,z.T)
        else:b[j,i]=(-1)**(i+j)*z.T
    assert set(b)=={(i,j) for i,j in product(d,repeat=2) if abs(i-j)<=2<=i+j}
    assert sum((2*j+1)*r for j,r in d.items())==988
    assert max(d)<=9 and max(d.values())<=30 and len(b)<=42
    # Map each normalized W_ij into a raw primitive transvectant leg.
    den=2**48
    assert sum(sum(x*x for x in z.flat) for z in b.values())<10**4*den*den
    v={}
    for (i,j),z in b.items():
        assert 0<c(i,j)<2**30
        a=(2*i+1)*c(i,j)
        def convert(x):
            r=isqrt((x*(D//den))**2//a)
            return r if x>=0 else -r
        v[i,j]=np.vectorize(convert,otypes=[object])(z)
    assert F(42*19*30**2*2**30,D**2)<F(1,2**260)
    assert 625*81*4*101**3*F(1,2**130)<F(1,10**25)
    show("input",digest,"legs",len(v))
    return d,v

def measure(m):
    a=np.zeros((25,25),dtype=object)
    for i,j in product(range(5),repeat=2):
        t=5*i+j
        a[t,t]=2*(i-2)*(j-2)
        if i<4 and j>0:a[t+4,t]=(i+1)*(5-j)
        if i>0 and j<4:a[t-4,t]=(5-i)*(j+1)
    es=[j*(j+1)-12 for j in range(5)]
    ds=[prod(e-h for h in es if h!=e) for e in es]
    s=lcm(*ds)
    I=np.eye(25,dtype=object)
    u=np.zeros_like(I);total=np.zeros_like(I)
    for j,(e,d) in enumerate(zip(es,ds)):
        z=I*(s//d)
        for h in es:
            if h!=e:z=z@(a-h*I)
        assert np.array_equal(a@z,e*z) and np.array_equal(z@z,s*z)
        assert np.trace(z)==s*(2*j+1)
        total+=z
        u+=abs(K+H*e//2)**m*z
    assert np.array_equal(total,s*I)
    if m==2:
        y=K*I+a*(H//2)
        assert np.array_equal(u,s*(y@y))
    return u,s*H**m

def gram(j,l,mid,u):
    x=np.zeros((len(mid),25),dtype=object)
    weights=np.zeros(25,dtype=object)
    for a,b in product(range(5),repeat=2):
        q=4-a-b-j
        if abs(q)>l:continue
        weights[5*a+b]=comb(2*l,q+l)*comb(4,a)*comb(4,b)
        for r,k in enumerate(mid):
            x[r,5*a+b]=form(j,k).get((a,k+q+b-2),0)*form(k,l).get((b,l+q),0)
    v=(x*weights)@u@x.T
    assert np.array_equal(v,v.T)
    return v

def terms(d,b,m):
    if not m:
        return D**2,[(j,l,x,c(j,l)*x) for (j,l),x in b.items()]
    u,s=measure(m)
    a=[]
    for j,l in product(d,repeat=2):
        mid=[k for k in d if (j,k) in b and (k,l) in b]
        if not mid:continue
        g=gram(j,l,mid,u)
        z=[b[j,k]@b[k,l] for k in mid]
        for i,x in enumerate(z):
            y=sum((w*t for w,t in zip(g[i],z)),np.zeros_like(x))
            a.append((j,l,x,y))
    return D**4*s,a

def squared(t,x,exact=False):
    y={j:np.zeros_like(a) for j,a in x.items()}
    w={j:np.zeros_like(a) for j,a in x.items()}
    for j,l,a,b in t:y[j]+=(a@x[l])@b.T
    for j,l,a,b in t:w[l]+=(2*j+1)*((a.T@y[j])@b)
    if exact:return w
    return {j:(a+a.T)/(2*(2*j+1)) for j,a in w.items()}

def positive(M):
    assert np.array_equal(M,M.T)
    r=max(abs(x) for x in M.flat)
    if not r:return False
    Q=np.linalg.eigh(np.asarray(M/r,dtype=float))[1]
    U=np.vectorize(lambda x:round(float(x)*2**68),otypes=[object])(Q)
    Y=(U.T@M)@U
    return all(2*Y[i,i]>sum(abs(x) for x in row) for i,row in enumerate(Y))

def check(d,b,m,goal):
    s,t=terms(d,b,m)
    f=[(j,l,a.astype(float)/float(D**(1+(m>0))),z.astype(float)/float(s//D**(1+(m>0)))) for j,l,a,z in t]
    I={j:np.eye(n) for j,n in d.items()}
    y=I
    for i in range(400):
        v=squared(f,y)
        y={j:I[j]+v[j]/float(goal**2) for j in d}
    z={j:np.vectorize(lambda a:round(float(a)*2**64),otypes=[object])(x) for j,x in y.items()}
    assert all(positive(x) for x in z.values())
    p=goal.numerator;q=goal.denominator
    w=squared(t,z,True)
    for j,x in z.items():
        assert positive((2*j+1)*p*p*s*s*x-q*q*w[j]),(m,j)
    show("strict",m,goal)

def main():
    assert all(os.environ.get(k)=="1" for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    show("pid",os.getpid(),"available",psutil.virtual_memory().available)
    d,b=legs()
    for m,goal in enumerate(("1.01","1.04","4.2")):check(d,b,m,F(goal))
    show("peak",getattr(psutil.Process().memory_info(),"peak_wset",None))
if __name__=="__main__":main()
