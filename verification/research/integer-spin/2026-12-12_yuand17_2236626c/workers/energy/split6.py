"""Exact central-bond split for degree-five and degree-six run operators.

No full six- or seven-site matrix is constructed. A rational rank factor
is checked against all pairs of free operator words before interpolation.
"""
from collections import defaultdict
from functools import cache
from fractions import Fraction as F
from itertools import product,permutations
from math import comb,factorial,lcm
import time,sys,os,json
from hashlib import sha256
import numpy as np
from scipy.linalg import qr
from core import HERE,KAPPA,jwrite
from skeleton import bond_entries,charge,down,invert,rho,cores,skeleton
import psutil
L=2*KAPPA.denominator

def allwords(ell,k):
    base=tuple(range(ell))
    for z in product(range(ell),repeat=k-ell):
        if z!=tuple(sorted(z)):continue
        yield from sorted(set(permutations(base+z)))

def split(ell,k):
    h=(ell+1)//2
    # Left and right generators are listed from each outer end.
    # Labels -1,-2,-3 denote Sz,S+,S-, respectively.
    cnt=defaultdict(int)
    for word in allwords(ell,k):
        m=word.count(h-1)
        for marks in product(range(4),repeat=m):
            x=[];y=[];p=L**(k-m);z=iter(marks)
            for j in word:
                if j<h-1:x.append(j)
                elif j>h-1:y.append(ell-1-j)
                else:
                    d=next(z)
                    if not d:p*=2*KAPPA.numerator
                    else:
                        x.append(-d);y.append(-d if d==1 else d-5)
                        p*=L if d==1 else L//2
            cnt[tuple(x),tuple(y)]+=p
    return cnt

def factor(table):
    xs=sorted({x for x,y in table});ys=sorted({y for x,y in table})
    mat=[[table.get((x,y),0) for y in ys] for x in xs]
    A=np.array(mat,dtype=float)
    _,r,col=qr(A,mode="economic",pivoting=True)
    rank=int(np.sum(abs(r.diagonal())>max(abs(r.diagonal()))*1e-12))
    col=list(map(int,col[:rank]))
    _,_,row=qr(A[:,col].T,mode="economic",pivoting=True)
    row=list(map(int,row[:rank]))
    X=[[t[j] for j in col] for t in mat]
    inv=invert([X[i] for i in row])
    Y=[[sum(a*mat[i][j] for a,i in zip(u,row)) for u in inv] for j in range(len(ys))]
    D=lcm(*(z.denominator for u in Y for z in u))
    Y=[[int(z*D) for z in u] for u in Y]
    for x,r in zip(X,mat):
        for y,z in zip(Y,r):assert sum(a*b for a,b in zip(x,y))==z*D
    return dict(zip(xs,X)),dict(zip(ys,Y)),D

@cache
def actions(h):
    pows=[5**(h-j-1) for j in range(h)]
    state=list(product(range(5),repeat=h))
    moves={}
    for i in range(-3,h-1):
        row=[]
        for ia,v in enumerate(state):
            if i<0:
                a=v[-1]
                if i==-1:m=[(ia,a-2)] if a!=2 else []
                elif i==-2:m=[(ia+1,4-a)] if a<4 else []
                else:m=[(ia-1,a)] if a>0 else []
            else:
                a,b=v[i:i+2]
                m=[(ia,L*(a-2)*(b-2)+2*KAPPA.numerator)]
                if a<4 and b>0:m.append((ia+pows[i]-pows[i+1],(4-a)*b*(L//2)))
                if a>0 and b<4:m.append((ia-pows[i]+pows[i+1],a*(4-b)*(L//2)))
            row.append(m)
        moves[i]=row
    return state,moves

def physical(h,k,side):
    state,moves=actions(h)
    out=defaultdict(lambda:defaultdict(int))
    for word,coef in side.items():
        scale=L**(k-sum(x>=0 for x in word))
        active=[(j,c*scale) for j,c in enumerate(coef) if c]
        if not active:continue
        for ia,v in enumerate(state):
            x={ia:1}
            for s in word:
                y=defaultdict(int)
                for j,a in x.items():
                    for i,c in moves[s][j]:y[i]+=a*c
                x=y
            for ib,b in x.items():
                p=tuple(5*i+j for i,j in zip(v,state[ib]))
                row=out[p]
                for j,c in active:row[j]+=b*c
    return {p:{i:z for i,z in row.items() if z} for p,row in out.items() if any(row.values())}

def basis(data,h):
    # Dummy suffix labels all have unit binomial factor.
    codes=list(product((0,6,12,18,24),repeat=4))
    raw={p+codes[i]:v for p,row in data.items() for i,v in row.items()}
    return cores(raw,h,False)

def divide(ell,k,check=False):
    if ell<=3 and not check:
        entries,den=bond_entries(ell,k)[k]
        left,lw=cores(entries,(ell+1)//2,False)
        right,rw=cores(entries,ell+1-(ell+1)//2,True)
        g={}
        for i,p in enumerate(lw):
            for j,q in enumerate(rw):
                t=p+tuple(reversed(q))
                if t in entries:g[i,j]=down(F(entries[t],den),rho(t))
        return left,right,g
    A,B,D=factor(split(ell,k))
    den=L**(3*k)*D*factorial(k)
    h=(ell+1)//2;h2=ell+1-h
    X=physical(h,k,A)
    Y=physical(h2,k,B)
    def entry(x,y):
        return sum(v*Y[y].get(i,0) for i,v in X[x].items())
    if check:
        raw,div=bond_entries(ell,k)[k]
        todo=len(raw)
        for x in X:
            for y in Y:
                if charge(x)+charge(y):continue
                p=x+tuple(reversed(y))
                z=entry(x,y)
                if z:
                    assert z*div==raw[p]*den
                    todo-=1
        assert todo==0
    left,lp=basis(X,h)
    right,rp=basis(Y,h2)
    g={}
    for i,x in enumerate(lp):
        for j,y in enumerate(rp):
            if charge(x)+charge(y):continue
            z=entry(x,y)
            if z:g[i,j]=down(F(z,den),rho(x)*rho(y))
    assert g
    return left,right,g

def pack(t):
    x,y,g=t
    return [x,y,[[i,j,z] for (i,j),z in g.items()]]
def unpack(t):
    x,y,g=t
    def side(u):
        return [(n,m,[(i,s,j,F(z)) for i,s,j,z in p]) for n,m,p in u]
    return side(x),side(y),{(i,j):F(z) for i,j,z in g}
TABLE_SHA="d059fb13eb61fd8f76650d8d6e68041235725fc7bd06263985f3a0c0e7fd784a"
def read_tables():
    a={f"split{l}{k}.json":json.loads((HERE/f"split{l}{k}.json").read_text())
       for k in (5,6) for l in range(1,k+1)}
    text=json.dumps(a,sort_keys=True,separators=(",",":")).encode("ascii")
    assert sha256(text).hexdigest()==TABLE_SHA
    return {(l,k):unpack(a[f"split{l}{k}.json"]) for k in (5,6) for l in range(1,k+1)}

if __name__=="__main__":
    t0=time.monotonic()
    proc=psutil.Process()
    print("pid",proc.pid,"available",psutil.virtual_memory().available,"cpu",psutil.cpu_percent(.3),flush=True)
    assert all(os.environ[n]=="1" for n in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"))
    if "--verify" in sys.argv:
        assert "--record" not in sys.argv
        reference=read_tables()
    for label in [k for k in sys.argv[1:] if k.isdigit()]:
        ell,k=map(int,label)
        assert 1<=ell<=k<=6
        if psutil.virtual_memory().available<5*2**30:raise MemoryError("low headroom")
        t=time.monotonic()
        a,b,c=divide(ell,k,"--check" in sys.argv)
        print(label,"ranks",[v for u,v,_ in a],[v for u,v,_ in b],"middle",len(c),
              "max",float(max(map(abs,c.values()))),"seconds",round(time.monotonic()-t,3),
              "peak",getattr(proc.memory_info(),"peak_wset",None),flush=True)
        if "--verify" in sys.argv:assert reference[ell,k]==(a,b,c)
        if "--record" in sys.argv:jwrite(HERE/f"split{label}.json",pack((a,b,c)))
