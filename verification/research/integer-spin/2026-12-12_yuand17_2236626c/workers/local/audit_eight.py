"""Independent count and interval audit of the even small-ring records in ../sources."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json
import sys
from time import perf_counter

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as la

from lyapunov10 import phase, TRIG

SOURCE = Path(__file__).resolve().parent.parent/'sources'
D = 1<<29
E = F(128,D)
OUTER = F(1,1<<20)
Y = 1<<23
Z = 1<<23
CUTS = {4:F(-33,2),6:F(-26),8:F(-71,2)}
ANGLES = {0:1,6:12,10:20,12:12,15:15}
SHIFT = F('4.76124821542906')
assert D*Y==2**52 and E<OUTER


def log(*args):
    print(*args,file=sys.stderr,flush=True)


def read(name):
    text = (SOURCE/name).read_text(encoding='utf-8-sig')
    return [json.loads(s) for s in text.splitlines() if s.startswith('{')]


def words(n,m):
    base = [5**j for j in range(n)]
    def letters(x):
        return [(x//r)%5 for r in base]
    index = {}
    reps = []
    for z in range(5**n):
        if z in index or sum(letters(z))!=2*n+m:
            continue
        cycle = [z]
        q = z
        while True:
            q = q//5+(q%5)*base[-1]
            if q==z:
                break
            assert q>z and q not in index
            cycle.append(q)
        assert n%len(cycle)==0
        index.update({x:(len(reps),i) for i,x in enumerate(cycle)})
        reps.append((z,len(cycle)))
    sizes = np.array([p for x,p in reps],dtype=np.int64)
    assert int(sizes.sum())==len(index)
    out = []
    for z,p in reps:
        x = letters(z)
        edges = []
        diagonal = 0
        for i in range(n):
            for step in (1,-1):
                j = (i+step)%n
                a,b = x[i],x[j]
                if step==1:
                    diagonal += (a-2)*(b-2)
                if a<4 and b>0:
                    q,l = index[z+base[i]-base[j]]
                    e = (4-a)*(a+1)*b*(5-b)*p
                    edges.append((q,l,step,e,4*reps[q][1]))
        out.append((diagonal,edges))
    return sizes,out


@lru_cache(None)
def coeff(n,num,den,z):
    assert num<=100*den
    r = isqrt((num*TRIG**2)//den)
    # Direct signed numerator, unit 2/D before Hermitian averaging.
    c,s = phase(z,15*n)
    return tuple((-u*r*(D//2)+TRIG**2//2)//TRIG**2 for u in (c,s))


def matrix(n,data,k,h):
    sizes,terms = data
    ii = np.flatnonzero((sizes*k)%n==0)
    pos = {int(v):i for i,v in enumerate(ii)}
    x,y,a,b = [],[],[],[]
    count = [0]*len(ii)
    for i,j in enumerate(ii):
        d,edges = terms[j]
        assert len(edges)<=2*n and abs(d)<=4*n
        x.append(i); y.append(i); a.append(d*(D//2)); b.append(0)
        for q,l,s,num,den in edges:
            if q not in pos:
                continue
            r,u = coeff(n,num,den,(h*s+30*k*l)%(30*n))
            x.append(pos[q]); y.append(i); a.append(r); b.append(u)
            count[pos[q]] += 1
    assert max(count)<=128 and (10*D+1)*128+32*D<2**63
    def mat(v):
        return sp.coo_matrix((np.asarray(v,dtype=np.int64),(x,y)),shape=(len(ii),)*2).tocsr()
    r,j = mat(a),mat(b)
    r = (r+r.T).tocsr()
    j = (j-j.T).tocsr()
    j.eliminate_zeros()
    assert maxrow(r,j)<128*D
    return ii,r,j


def maxrow(a,b):
    return int((abs(a)+abs(b)).sum(axis=1).max())


def real(a,b):
    return (a.astype(float) if not b.nnz else a.astype(complex)+1j*b)/D


def integer(x,q):
    return np.rint(x*q).astype(np.int64)


def rounded(x,q):
    return integer(x.real,q),integer(x.imag,q)


def bound(x,t):
    assert x.dtype==np.int64 and int(x.min())>=-t and int(x.max())<=t


def sq(u,v):
    return sum(int(x)**2 for a in (u,v) for x in a.flat)


def top(u,v,den):
    return F(isqrt(sq(u,v))+1,den)


def choose(n,m,data,cut):
    ids,a,b = matrix(n,data,0,0)
    assert not b.nnz
    off = a-sp.diags(a.diagonal(),dtype=np.int64)
    assert not off.nnz or max(off.data)<=0
    target = cut+F(1,4)
    assert (target*D).denominator==1
    c = a-sp.eye(len(ids),format='csr',dtype=np.int64)*int(D*target)
    z = np.random.default_rng(1812).normal(size=len(ids))
    if m>=3 or n==8 and m==2:
        sizes = [0]
        perm = ids
    else:
        _,v = la.eigsh(a.astype(float)/D,k=1,which='SA',v0=z)
        perm = np.argsort(-np.abs(v[:,0]))
        sizes = [t for t in (0,4,8,12,16,24,32,48,64,80,96,112,128) if t<len(ids)]
    for count in sizes:
        good = np.sort(perm[count:])
        cp = c[good,:][:,good]
        y,info = la.cg(cp.astype(float)/D,np.ones(len(good)),rtol=1e-9,maxiter=512)
        w = integer(y/abs(y).max(),1<<24)
        if min(w)<=0:
            continue
        assert int(abs(cp).sum(axis=1).max())*int(max(w))<2**63
        if min(cp@w)>0:
            return np.sort(perm[:count]),int(min(cp@w))
    raise ValueError(('positive vector',n,m))


def rank_bound(a,b,pivot,n,r):
    p = np.flatnonzero(pivot)
    q = np.flatnonzero(~pivot)
    assert r<=len(p)
    if r==len(p):
        return F(1)
    t = CUTS[n]
    assert (D*t).denominator==1 and F(1,4)-2*E>F(1,5)
    a = a-int(D*t)*sp.eye(len(pivot),format='csr',dtype=np.int64)
    ca,cb = a[q,:][:,q],b[q,:][:,q]
    ha,hb = a[p,:][:,q],b[p,:][:,q]
    solver = la.splu(real(ca,cb).tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.)
    x,y = rounded(solver.solve(real(ha,hb).conj().T.toarray()),Y)
    del solver
    bound(x,4*Y); bound(y,4*Y)
    assert maxrow(a,b)<=192*D and 192*D*5*Y<2**63
    u = ca@x-cb@y-Y*ha.T.toarray()
    v = ca@y+cb@x+Y*hb.T.toarray()
    rx = top(u,v,D*Y)
    eta = rx*(top(x,y,Y)+5*rx)
    # Reconstruct W at denominator 2*D*Y, then round again to 1/Z.
    el,ei = ha@x-hb@y,ha@y+hb@x
    bound(el,256*D*Y); bound(ei,256*D*Y)
    assert (2*192+512)*D*Y<2**63
    w = 2*Y*a[p,:][:,p].toarray()-el-el.T
    j = 2*Y*b[p,:][:,p].toarray()-ei+ei.T
    den = (2*D*Y)//Z
    w,j = (w+den//2)//den,(j+den//2)//den
    # A positive subspace trial rather than the original rank-penalty test.
    mat = (w+1j*j)/Z
    e,o = np.linalg.eigh((mat+mat.conj().T)/2)
    vals = integer(e[r:],Z)
    u,v = rounded(o[:,r:],Z)
    bound(u,Z); bound(v,Z)
    bound(vals,256*Z); bound(w,256*Z); bound(j,256*Z)
    assert (2*len(p)+1)*256*Z*Z<2**63
    er = top(w@u-j@v-u*vals,w@v+j@u-v*vals,Z**2)
    aa = u.T@u+v.T@v-Z**2*np.eye(len(p)-r,dtype=np.int64)
    bb = u.T@v-v.T@u
    defect = top(aa,bb,Z**2)
    assert defect<F(1,1000)
    margin = (F(int(min(vals)),Z)-2*er-256*defect
              -(1+defect)*(eta+F(len(p),Z)))
    assert margin>0,(n,r,len(p),float(margin),float(eta))
    return margin


def check_low(a,b,intervals,n):
    if not intervals:
        return
    u = np.random.default_rng(441).normal(size=a.shape[0])
    vals,v = la.eigsh(real(a,b),k=len(intervals),which='SA',tol=1e-12,v0=u)
    last = None
    for i,(lo,hi) in zip(np.argsort(vals),intervals):
        l,h = F(lo,10**9),F(hi,10**9)
        assert (last is None or last<l) and l<=h<CUTS[n]-OUTER
        last = h
        z = int(round(float(vals[i])*D))
        assert abs(z)<=64*D
        x,y = rounded(v[:,i],1<<34)
        bound(x,1<<35); bound(y,1<<35)
        lhs = np.zeros(len(x),dtype=object)
        rhs = np.zeros(len(y),dtype=object)
        for part in [1,1<<13]:
            if part==1:
                q,t = x%(1<<13),y%(1<<13)
            else:
                q,t = x//part,y//part
            bound(q,1<<22); bound(t,1<<22)
            assert 192*D*2**22<2**63
            lhs += (a@q-b@t-z*q).astype(object)*part
            rhs += (a@t+b@q-z*t).astype(object)*part
        assert sq(x,y)>0
        dist = min(F(z,D)-l,h-F(z,D))-E
        assert dist>0 and dist**2*D**2*sq(x,y)>=sq(lhs,rhs),(n,l,h)


def spectrum(n):
    allrows = read(f'short{n}.txt') if n<8 else read('eight_m0.txt')+read('eight_m1.txt')
    rows = {(r['mag'],r['k'],r['angle']):r for r in allrows if 'k' in r}
    guard = {r['mag']:r for r in (read('eight_guards.txt') if n==8 else allrows) if 'k' not in r}
    out = {i:[] for i in ANGLES}
    total = 0
    info = []
    for m in range(4):
        data = words(n,m)
        g = m in guard
        assert g==(m>=3 or n==8 and m==2)
        t = CUTS[n] if not g else F(guard[m]['lower'])+OUTER-F(1,4)
        piv,slack = choose(n,m,data,t)
        log('n',n,'m',m,'pivots',len(piv),'guard',g,'time',round(perf_counter()-START,1))
        if g:
            assert len(piv)==0 and F(guard[m]['lower'])==t+F(1,4)-OUTER
            if n<8:
                assert F(guard[m]['lower'])>CUTS[n]
            else:
                assert F(guard[m]['lower'])=={2:F(-149,4),3:F(-73,2)}[m]-OUTER
            info.append(dict(m=m,guard_margin=slack))
            continue
        worst = F(10**3)
        count = 0
        for h in ANGLES:
            dim = 0
            for k in range(n if m else n//2+1):
                ids,a,b = matrix(n,data,k,h)
                row = rows.pop((m,k,h))
                low = row['low']
                assert len(ids)==row['dim']
                worst = min(worst,rank_bound(a,b,np.isin(ids,piv),n,len(low)))
                check_low(a,b,low,n)
                mult = 2 if m or k not in (0,n//2) else 1
                out[h].extend(low*mult)
                dim += len(ids)*(1 if m else mult)
                count += 1
            assert dim==sum(map(int,data[0]))
        total += count
        info.append(dict(m=m,pivots=len(piv),minor_margin=slack,blocks=count,
                         positive_subspace_margin_floor_1e8=int(worst*10**8)))
        if m==0 and n==8:
            x,y,z = sorted(out[0])
            assert y[1]<F(-149,4)*10**9-OUTER*10**9<z[0]
            assert z[1]<F(-73,2)*10**9-OUTER*10**9
    assert not rows
    return out,([z,z] if n==8 else []),info


@lru_cache(None)
def exp(x):
    y = abs(x)
    assert y<32
    term = val = F(1)
    for i in range(1,151):
        term *= y/i
        val += term
    hi = val+2*term*y/151
    if x<0:
        val,hi = 1/hi,1/val
    grid = 10**22
    return F((val*grid)//1,grid),F(-((-hi*grid)//1),grid)


def scalar(n,low,extra):
    full = {}
    s = 10**9
    for h in ANGLES:
        def energy(v,side):
            return exp(-8*(n*SHIFT+F(v,s)))[side]
        lo = sum(energy(b,0) for a,b in low[h])
        hi = sum(energy(a,1) for a,b in low[h]+extra)
        hi += (5**n-len(low[h])-len(extra))*exp(-8*(n*SHIFT+CUTS[n]-OUTER))[1]
        full[h] = lo,hi
    a,b = (sum(F(w,60)*full[h][d] for h,w in ANGLES.items()) for d in range(2))
    l,u = {4:(4007979632,4008054270),6:(393706513,393721151),8:(190951372,191022253)}[n]
    assert F(l,10**8)<a<=b<F(u,10**8),(n,float(a),float(b))
    if n==8:
        assert F(3286772913,10**8)<full[0][0]<=full[0][1]<F(3287041962,10**8)
    def enc(x,y):
        return [int(x*10**12),-int((-y*10**12)//1)]
    return dict(A=enc(a,b),F0=enc(*full[0]),counts=[len(low[h]) for h in ANGLES])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    START = perf_counter()
    out = []
    for n in map(int,sys.argv[1:] or (4,6,8)):
        low,extra,info = spectrum(n)
        out.append(dict(n=n,beta=8,scale=10**12,charges=info,**scalar(n,low,extra)))
        log('accepted',n,'elapsed',round(perf_counter()-START,2))
    print(json.dumps(out,indent=2))
