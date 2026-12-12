"""Exact local fourth-order tiles in a low-amplitude interpolation basis.

The physical matrices are built from the bond action on integer spin labels.
Pivot decisions use floating QR but every interpolating equation is exact.
"""
from fractions import Fraction as F
from itertools import product
from math import comb,factorial,isqrt
from collections import defaultdict
from functools import cache
import time
import numpy as np
from scipy.linalg import qr
from core import KAPPA

@cache
def rho(word):
    # Physical letter 5*a+b means incoming a, outgoing b.
    u=F(1)
    for e in word:u*=F(comb(4,e//5),comb(4,e%5))
    return u
def charge(word):
    return sum(e%5-e//5 for e in word)
def down(coef,square,grid=2**110):
    a=coef*coef*square
    z=isqrt((a.numerator*grid**2)//a.denominator)
    return F(z if coef>=0 else -z,grid)

def bond_entries(ell,kmax=4):
    # Y in unnormalized spin coordinates, common denominator L.
    n=ell+1;L=2*KAPPA.denominator
    powers=[5**(n-1-i) for i in range(n)]
    digits=list(product(range(5),repeat=n))
    local=[]
    for z,v in enumerate(digits):
        moves=[]
        for i in range(ell):
            a,b=v[i:i+2]
            steps=[(z,L*(a-2)*(b-2)+2*KAPPA.numerator)]
            if a<4 and b>0:steps.append((z+powers[i]-powers[i+1],(4-a)*b*(L//2)))
            if a>0 and b<4:steps.append((z-powers[i]+powers[i+1],a*(4-b)*(L//2)))
            moves.append(steps)
        local.append(moves)
    out={k:{} for k in range(ell,kmax+1)}
    for ia,a in enumerate(digits):
        q={(ia,0):1}
        for degree in range(1,kmax+1):
            r=defaultdict(int)
            for (z,mask),value in q.items():
                for i,steps in enumerate(local[z]):
                    m=mask|(1<<i)
                    if m.bit_count()+kmax-degree<ell:continue
                    for w,c in steps:r[w,m]+=value*c
            q=r
            if degree>=ell:
                for (ib,m),value in r.items():
                    if m==(1<<ell)-1 and value:
                        key=tuple(5*x+y for x,y in zip(a,digits[ib]))
                        assert charge(key)==0
                        out[degree][key]=value
    return {k:(entries,L**k*factorial(k)) for k,entries in out.items()}

def invert(mat):
    n=len(mat)
    a=[list(map(F,row))+[F(int(i==j)) for j in range(n)] for i,row in enumerate(mat)]
    for i in range(n):
        h=next(k for k in range(i,n) if a[k][i])
        a[i],a[h]=a[h],a[i]
        a[i]=[v/a[i][i] for v in a[i]]
        for k in range(n):
            if k==i:continue
            b=a[k][i]
            if b:a[k]=[v-b*w for v,w in zip(a[k],a[i])]
    return [r[n:] for r in a]

def interpolate(data):
    """Map row to an exact linear combination of selected rows in binomial coordinates."""
    keys=sorted(data)
    cols=sorted(set().union(*(set(data[k]) for k in keys)))
    ci={v:i for i,v in enumerate(cols)}
    mat=np.zeros((len(keys),len(cols)),float)
    for i,k in enumerate(keys):
        for v,z in data[k].items():mat[i,ci[v]]=float(z)*float(rho(k)*rho(v))**.5
    _,r,ix=qr(mat.T,mode='economic',pivoting=True,check_finite=False)
    rank=int(np.sum(abs(r.diagonal())>max(abs(r.diagonal()))*1.e-11))
    assert rank>0
    picks=list(map(int,ix[:rank]))
    for _ in range(100):
        _,_,jx=qr(mat[picks],mode='economic',pivoting=True,check_finite=False)
        piv=[cols[j] for j in jx[:rank]]
        a=[[data[k].get(x,0) for x in piv] for k in keys]
        inv=invert([a[j] for j in picks])
        c=[[sum(u*v for u,v in zip(row,column)) for column in zip(*inv)] for row in a]
        obj,i,j=max((x*x*rho(keys[i])/rho(keys[picks[j]]),i,j)
                    for i,row in enumerate(c) for j,x in enumerate(row))
        if obj<=F(121,100):break
        picks[j]=i
    else:raise ValueError("unstable interpolation")
    for i,row in enumerate(c):
        y=defaultdict(F)
        for j,x in enumerate(row):
            if not x:continue
            for k,v in data[keys[picks[j]]].items():y[k]+=x*v
        assert {k:v for k,v in y.items() if v}==data[keys[i]],(rank,keys[i])
    return [keys[p] for p in picks],dict(zip(keys,c))

def cores(entries,nside,right):
    data={tuple(reversed(k)) if right else k:v for k,v in entries.items()}
    selected=[()]
    levels=[]
    for width in range(1,nside+1):
        prev={k:i for i,k in enumerate(selected)}
        group={}
        for k,v in data.items():
            if k[:width-1] not in prev:continue
            h=k[:width]
            group.setdefault(charge(h),{}).setdefault(h,{})[k[width:]]=v
        selected=[]
        sources=[]
        for q in sorted(group):
            pivots,c=interpolate(group[q])
            off=len(selected)
            selected.extend(pivots)
            for h,row in c.items():
                idx=prev[h[:-1]];symbol=h[-1]
                for j,x in enumerate(row):
                    if x:
                        coef=down(x,rho(h)/rho(pivots[j]))
                        assert abs(coef)<=F(11,10)
                        sources.append((idx,symbol,off+j,coef))
        levels.append((len(prev),len(selected),sources))
    return levels,selected

def skeleton(entries,den,cut):
    n=len(next(iter(entries)))
    left,lp=cores(entries,cut,False)
    right,rp=cores(entries,n-cut,True)
    coupling={}
    for i,x in enumerate(lp):
        for j,y in enumerate(rp):
            word=x+tuple(reversed(y))
            if word in entries:
                z=down(F(entries[word],den),rho(word))
                assert abs(z)<20000
                coupling[i,j]=z
    return left,right,coupling

def build(max_order=4):
    data={}
    for ell in range(1,max_order+1):
        for k,(a,b) in bond_entries(ell,max_order).items():
            cut=(ell+1)//2
            data[ell,k]=skeleton(a,b,cut)
    return data

if __name__=="__main__":
    start=time.monotonic()
    for ell in range(1,5):
        for k,(a,b) in bond_entries(ell).items():
            u,v,g=skeleton(a,b,(ell+1)//2)
            print((ell,k),"n",len(a),"ranks",[e[1] for e in u],[e[1] for e in v],
                  "middle",len(g),"largest",float(max(map(abs,g.values()))),
                  "total seconds",round(time.monotonic()-start,3),flush=True)
