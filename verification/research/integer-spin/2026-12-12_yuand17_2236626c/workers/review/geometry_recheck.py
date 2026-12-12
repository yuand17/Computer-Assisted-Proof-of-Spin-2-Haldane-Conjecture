"""Independent test of all magnetic rows, parity indices and insertion words.

Run python -B workers/review/geometry_recheck.py. The integer oracle uses
transvectants, physical basis vectors, and an explicit change of basis. Imports
from the energy directory are the candidate routines being tested.
"""
from collections import Counter
from fractions import Fraction as R
from functools import cache
from itertools import product
from math import comb, isqrt, perm
from pathlib import Path
from types import FunctionType, SimpleNamespace
import sys
import numpy as np
from stationary_recheck import read_tensor,form,one,SOURCE
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"energy"))
import core as C
import magnetic as M
if not __debug__:raise RuntimeError("Enable assertions")
d,m=read_tensor()
cc={(j,k):one(j,k) for j,k in m}

@cache
def highest(j,k,s):
    # Spin s highest monomial acting by transvection from V_k to V_j.
    t=s+k-j
    w={b-k:comb(2*k,b)*perm(2*k-b,t)//perm(2*k,t) for b in range(2*k+1-t)}
    assert all(v==comb(j+k-s,k+q) for q,v in w.items())
    z=sum(R(v*v,comb(2*j,j+s+q)*comb(2*k,k+q)) for q,v in w.items())
    return w,z

def channels():
    import json
    q,mm=C.reduced_tensor(json.loads(SOURCE.read_bytes()))
    assert q==d and mm.keys()==m.keys()
    for (j,k),w in m.items():
        assert np.array_equal(w,mm[j,k])
        assert C.coeff(j,k)==cc[j,k]
        for a,p in enumerate(C.intertwiner(j,k)):
            for r,b in np.ndindex(p.shape):
                expected=form(j,k).get((a,b),0) if r==a+b-2-k+j else 0
                assert p[r,b]==expected
    count=rows=0
    for s in range(21):
        pairs=[(j,k) for j,k in product(d,repeat=2) if abs(j-k)<=s<=j+k]
        table={}
        for j,k in pairs:
            u,g=highest(j,k,s)
            assert g==C.g(j,k,s)==highest(k,j,s)[1]
            for q,z in u.items():
                assert highest(k,j,s)[0][-q-s]==z
                assert (-1)**(j-(q+s)+k-q)==(-1)**(j+k-s)
            for l,h in pairs:
                if (j,l) not in m or (k,h) not in m:continue
                v,f=highest(l,h,s)
                # Contract in the raw binomial gauge. Reconstruct *every* row.
                out=Counter()
                for b,val in v.items():
                    for a in range(5):
                        z=(comb(4,a)*form(j,l).get((a,l+b+s),0)
                           *form(k,h).get((a,h+b),0)*val)
                        if z:out[b+a-2]+=z
                assert set(out)<=set(u)
                r=sum(out.values())//sum(u.values())
                assert all(out[q]==r*z for q,z in u.items())
                y=C.ang(s,j,k,l,h)
                if r==0:assert y==0
                else:
                    assert y*r>0
                    e=R(1,2**49)
                    val=r*r*g/f/cc[j,l]/cc[k,h]
                    assert (abs(R(y))-e)**2<=val<=(abs(R(y))+e)**2
                    assert val<(16+R(1,2**159))**2
                table[j,k,l,h]=y
                rows+=len(u)
                count+=1
        for (j,k,l,h),y in table.items():
            assert y==(-1)**(j+k+l+h)*table[k,j,h,l]
    print("angular entries",count,"output multiplet rows",rows,flush=True)

def geometry():
    # Full multiplicity index coverage. Then test dense assembly at all spin
    # labels but at most two copies per irrep to keep matrix sizes tiny.
    total=0
    for small in (False,True):
        ds={j:min(2,d[j]) if small else d[j] for j in d}
        B={(j,k):np.array([[((a+3)*(j+2)-7*(k+1)+b)/64 for b in range(ds[k])]
                           for a in range(ds[j])]) for j,k in m}
        T=SimpleNamespace(dims=ds,B=B)
        n2=0
        for s in range(21):
            basis=[(j,i,k,h) for j in ds for i in range(ds[j])
                             for k in ds for h in range(ds[k]) if abs(j-k)<=s<=j+k]
            idx={p:t for t,p in enumerate(basis)}
            free=[(j,i,k,h) for (j,i,k,h) in basis if (j,i)<(k,h)]
            fix=[p for p in basis if p[:2]==p[2:]]
            if small:
                Z=np.zeros((len(basis),len(basis)))
                for a,(j,i,k,h) in enumerate(basis):
                    for b,(l,p,r,q) in enumerate(basis):
                        if (j,l) in B and (k,r) in B:
                            Z[a,b]=B[j,l][i,p]*B[k,r][h,q]*C.ang(s,j,k,l,r)
            for sig in (1,-1):
                target=set(free+(fix if sig==(-1)**s else []))
                sec=C.Sector(T,s,sig)
                n=sec.shape[0]
                assert n==len(target)
                seen=set()
                if small:P=np.zeros((len(basis),n))
                for (j,k),(sl,I,H,t) in sec.loc.items():
                    for a,i,h,flip in zip(range(sl.start,sl.stop),I,H,t,strict=True):
                        p=(j,int(i),k,int(h))
                        assert p in target and p not in seen
                        seen.add(p)
                        assert flip==(p[:2]!=p[2:])
                        if small:
                            P[idx[p],a]=1
                            if flip:
                                P[idx[k,int(h),j,int(i)],a]=sig*(-1)**(j+k-s)
                                P[:,a]/=np.sqrt(2.)
                assert seen==target
                if small:
                    assert np.max(abs(P.T@P-np.eye(n)),initial=0)<1e-14
                    assert np.max(abs(P.T@Z@P-sec.dense()),initial=0)<1e-13
                else:
                    total+=(2*s+1)*n
                n2+=n*n
        print("at most",max(ds.values()),"copies, sum of squared dimensions",n2,flush=True)
    assert total==1573**2
    print("all 42 sector dimensions cover",total,flush=True)

K=R(476124819623059,10**14)
class Symbol:
    """Formal linear combination of noncommuting one-site transfer words."""
    def __init__(self,dic=None):
        self.d={():R(1)} if dic is None else dic
    def __add__(self,y):
        t=Counter(self.d);t.update(y.d)
        return Symbol(dict(t))
    def __rmul__(self,r):return Symbol({k:r*v for k,v in self.d.items()})
    def __mul__(self,y):
        t=Counter()
        for a,x in self.d.items():
            for b,z in y.d.items():t[a+b]+=x*z
        return Symbol(dict(t))
    def __eq__(self,y):return self.d==y.d

class Algebra:
    def apply(self,x,word=(),adj=False):
        p=Symbol({(word,):R(1)})
        return x*p if adj else p*x

def combine(*v):return sum(v,Symbol({}))
def dot(l,r):return l*r

def ladder(a,w):
    c=1;z=0
    for step in reversed(w):
        if not step:c*=a-2
        else:
            a+=step
            if not 0<=a<=4:return 0,0,0
            c*=a if step==1 else 4-a
            z+=1
    return a,c,z

def tile_action(tile,p):
    out=Counter()
    for w,x in tile.d.items():
        assert len(w)==len(p)
        f=0;q=[]
        for a,ww in zip(p,w):
            b,c,z=ladder(a,ww)
            q.append(b)
            x*=c
            f+=z
        if not x:continue
        assert not f%2
        out[tuple(q)]+=x/2**(f//2)
    return out

def direct(X,bond):
    out=Counter()
    for p,v in X.items():
        a,b=p[bond:bond+2]
        out[p]+=((a-2)*(b-2)+K)*v
        if a<4 and b>0:
            q=p[:bond]+(a+1,b-1)+p[bond+2:]
            out[q]+=R((a+1)*(5-b),2)*v
        if a>0 and b<4:
            q=p[:bond]+(a-1,b+1)+p[bond+2:]
            out[q]+=R((5-a)*(b+1),2)*v
    return out

def physical():
    assert K==C.KAPPA
    # Re-evaluate the candidate's literal formula on the free algebra of
    # single-site insertions. No approximate Kraus matrix is used.
    env=dict(vars(M));env.update(combine=combine,dot=dot,scale=lambda r,p:r*p)
    f=FunctionType(M.Magnetic.tiles.__code__,env,argdefs=(None,))
    tx,ty,bx,by,v,w=f(Algebra(),Symbol(),Symbol())
    assert tx==ty and bx==by
    for length in range(3):
        for word in product([-1,0,1],repeat=length):
            out=[]
            for a in range(5):
                b,c,z=ladder(a,word)
                if c:
                    square=R(c*c*comb(4,b),2**z*comb(4,a))
                    out.append((a-2,b-2,(1 if c>0 else -1)*isqrt((square*2**160).__floor__())))
            assert tuple(out)==M.physical(word)
    for p in product(range(5),repeat=2):
        u=direct({p:1},0)
        assert tile_action(bx,p)==u
        assert tile_action(v,p)==direct(u,0)
    for p in product(range(5),repeat=3):
        a=direct(direct({p:1},0),1)
        a.update(direct(direct({p:1},1),0))
        assert tile_action(w,p)==a
    print("physical ladder and full insertion identities verified",flush=True)

if __name__=="__main__":
    channels();geometry();physical()
