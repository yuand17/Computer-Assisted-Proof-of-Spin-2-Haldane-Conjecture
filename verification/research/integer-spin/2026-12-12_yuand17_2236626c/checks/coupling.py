"""Dyadic spin-addition construction for the D137 auxiliary trials.
No old coupled matrices, eigensystem or angular coefficients are used.
"""
from pathlib import Path
from functools import cache
from fractions import Fraction as F
from math import isqrt,comb
import hashlib,json
import numpy as np
from scipy import sparse
ROOT=Path(__file__).resolve().parents[1]
FILE=ROOT.parent/"2026-12-01_yuand17_ad16b1b8"/"workers/bootstrap/covariant137.json"
S=1<<108
DEN=1<<45
def mul(*v):
    out=S
    for e in v:out=out*e//S
    return out
def root(p,q=1):
    assert p>=0 and q>0
    return isqrt((S*S*p)//q)
def triangle(i,j,k):
    return abs(i-j)<=k<=i+j
@cache
def components(i,j,J,M):
    """Normalized product-basis coefficients keyed by the first magnetic weight."""
    assert triangle(i,j,J) and abs(M)<=J
    u=i+j-J
    a={2*i-b:(-1)**b*comb(u,b) for b in range(u+1)}
    # e_r=|r>/sqrt(C(2i,r)), and lowering multiplies by r.
    for t in range(J,M,-1):
        nxt={}
        for r,y in a.items():
            l=i+j+t-r
            if r:nxt[r-1]=nxt.get(r-1,0)+r*y
            if l:nxt[r]=nxt.get(r,0)+l*y
        a=nxt
    sq={r:F(v*v,comb(2*i,r)*comb(2*j,M+i+j-r)) for r,v in a.items()}
    norm=sum(sq.values())
    out={}
    for r,v in a.items():
        h=sq[r]/norm
        out[r-i]=(-1 if v<0 else 1)*root(h.numerator,h.denominator)
    return out

@cache
def z(i,k,m):
    if abs(m)>min(i,k) or abs(i-k)>1:return 0
    if i==k:return m*S
    return root(max(i,k)**2-m*m)

@cache
def plus(i,k,m):
    if abs(m)>k or abs(m+1)>i:return 0
    v=mul(root((k-m)*(k+m+1)),z(i,k,m+1))
    if abs(m)<=i:v-=mul(root((i-m)*(i+m+1)),z(i,k,m))
    return v

@cache
def scalar(i,j,k,l,J):
    """Vector dot product from (k,l) to (i,j), tested at M=J."""
    if abs(i-k)>1 or abs(j-l)>1:return 0
    a=components(i,j,J,J)
    b=components(k,l,J,J)
    total=0
    for m,w in b.items():
        n=J-m
        total+=2*mul(w,a.get(m,0),z(i,k,m),z(j,l,n))
        total+=mul(w,a.get(m+1,0),plus(i,k,m),plus(l,j,n-1))
        total+=mul(w,a.get(m-1,0),plus(k,i,m-1),plus(j,l,n))
    assert abs(total)<=256*S
    return total//2

@cache
def last(i,j,k):
    """Last spin-two reduced z, between (i,2)->j and (i,2)->k."""
    if j+k==0 or abs(j-k)>1:return 0
    m=j if j==k else 0
    den=z(j,k,m);assert den>=S and den%S==0
    w=components(i,2,j,m);v=components(i,2,k,m)
    return sum(mul(t,v.get(p,0))*(m-p) for p,t in w.items())//(den//S)

def data(filename=FILE):
    obj=json.loads(filename.read_text(encoding="utf-8"))
    js=obj['virtual_spins'];sc=obj['scale']
    matrices=[]
    for r in ['q','c']:
        d={}
        for i,j,n in obj[r]:
            a=n*S//sc
            assert (i,j) not in d and abs(a)<16*S
            if r=='q':assert js[i]==js[j]
            else:assert abs(js[i]-js[j])<=1 and abs(a)<2*S
            d[i,j]=d[j,i]=a
        matrices.append(d)
    return js,*matrices

def side(inp,grow):
    js,Q,B=inp
    ls=[(j,a) for a,i in enumerate(js) for j in (range(abs(i-2),i+3) if grow else (i,))]
    h={};v={}
    for j,a in ls:
        hs=[];vs=[]
        for k,b in ls:
            if j==k:
                u=Q.get((a,b),0)
                if grow and (a,b) in B:
                    u+=mul(B[a,b],scalar(js[a],2,js[b],2,j))
                if u:hs.append(((k,b),u))
            if grow:t=last(js[a],j,k) if a==b else 0
            else:t=B.get((a,b),0)
            if t:vs.append(((k,b),t))
        h[j,a]=hs;v[j,a]=vs
    return ls,h,v

def sectors(dat,c):
    left=side(dat,c>1)
    right=side(dat,c>0)
    l,ha,va=left;r,hb,vb=right
    for J in range(max(x[0] for x in r)+max(x[0] for x in l)+1):
        states=[(a,b) for a in l for b in r if triangle(a[0],b[0],J)]
        for parity in ((-1,1) if c%2==0 else (0,)):
            index={};basis=[]
            for a,b in states:
                eta=parity*(-1)**(a[0]+b[0]-J)
                if parity and (a>b or (a==b and eta<0)):continue
                d=2 if parity and a!=b else 1
                index[a,b]=(len(basis),1,d)
                if d==2:index[b,a]=(len(basis),eta,d)
                basis.append((a,b,d))
            if not basis:continue
            ind=[0];col=[];entries=[]
            for a,b,d in basis:
                i,j=a[0],b[0]
                row={}
                def add(key,num):
                    x=index.get(key)
                    if x is None:return
                    h,eta,size=x
                    term=mul(num,root(d,size)) if d!=size else num
                    row[h]=row.get(h,0)+eta*term
                for A,Z in ha[a]:add((A,b),Z)
                for B,Z in hb[b]:add((a,B),Z)
                for A,Z in va[a]:
                    for B,Y in vb[b]:
                        if not triangle(A[0],B[0],J):continue
                        add((A,B),mul(Z,Y,scalar(i,j,A[0],B[0],J)))
                for h,w in sorted(row.items()):
                    val=(w*DEN+S//2)//S
                    assert abs(val)<1<<53
                    if val:col.append(h);entries.append(val)
                ind.append(len(col))
            n=len(basis)
            H=sparse.csr_matrix((np.array(entries,dtype=np.int64),col,ind),shape=(n,n))
            diff=H-H.T
            assert np.max(np.abs(diff.data),initial=0)<=1
            H=sparse.tril(H,k=-1,format="csr")+sparse.tril(H,k=-1,format="csr").T+sparse.diags(H.diagonal(),format="csr",dtype=np.int64)
            H.sort_indices()
            assert H.dtype==np.int64 and not (H-H.T).nnz
            yield J,parity,H
def digest(H):
    a=hashlib.sha256()
    for x in (H.indptr,H.indices,H.data):a.update(x.astype('<i8').tobytes())
    return a.hexdigest()
if __name__=="__main__":
    from scipy.sparse.linalg import eigsh
    for c in range(3):
        n=0;maxn=0;nnz=0;maxdeg=0;maxrs=0
        for j,p,H in sectors(data(),c):
            n+=(2*j+1)*H.shape[0]
            maxn=max(maxn,H.shape[0])
            maxdeg=max(maxdeg,max(np.diff(H.indptr)))
            maxrs=max(maxrs,np.max(np.asarray(abs(H).sum(axis=1)))/DEN)
            nnz+=H.nnz
            if j<=1:print(c,j,p,H.shape,H.nnz,eigsh(H.astype(float)/DEN,k=1,which="SA",return_eigenvectors=False),flush=True)
        print('summary',c,n,maxn,nnz,maxdeg,maxrs,flush=True)
        assert n==137**2*5**c
