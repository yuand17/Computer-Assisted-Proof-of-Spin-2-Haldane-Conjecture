"""Spin-two singlet link action on a cyclic orbit basis."""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
import math


def links(n):
    """Noncrossing arcs, no self-pairing, four ends per site."""
    def visit(site, stack, edges):
        if site == n:
            assert not stack
            yield tuple(sorted(edges))
            return
        for c in range(min(4, len(stack))+1):
            if len(stack)+4-2*c > 4*(n-site-1):
                continue
            k = len(stack)-c
            yield from visit(site+1,stack[:k]+(site,)*(4-c),
                             edges+tuple((a,site) for a in stack[k:]))
    yield from visit(0,(),())


def rot(edges,k,n):
    return tuple(sorted((x,y) if x<y else (y,x)
                        for a,b in edges for x,y in [((a+k)%n,(b+k)%n)]))


def mirror(edges,n):
    return tuple(sorted((n-b-1,n-a-1) for a,b in edges))


def remove_pair(edges,x,y):
    a = list(edges)
    a.remove(x)
    a.remove(y)
    return a


def resolve(edges,mult,out):
    for p,(i,k) in enumerate(edges):
        for q in range(p+1,len(edges)):
            j,l = edges[q]
            if j>=k:
                break
            if i<j and k<l:
                cut = remove_pair(edges,(i,k),(j,l))
                resolve(tuple(sorted(cut+[(i,j),(k,l)])),mult,out)
                resolve(tuple(sorted(cut+[(i,l),(j,k)])),mult,out)
                return
    out[edges] += mult


def action(edges,n,bonds=None):
    """Integer columns for B=8n-2H."""
    out = defaultdict(int)
    out[edges] = 0
    for k in (range(n) if bonds is None else bonds):
        e = rot(edges,-k,n)
        p = e.count((0,1))
        out[edges] += p*(9-p)
        a = Counter(y for x,y in e if x==0 and y>1)
        b = Counter(y for x,y in e if x==1)
        assert sum(a.values()) == sum(b.values()) == 4-p
        for u,v in product(a,b):
            assert v<=u
            if v==u:
                continue
            reduced = remove_pair(e, (0,u),(1,v))
            rec = tuple(sorted(reduced+[(0,1),(v,u)]))
            resolve(rot(rec,k,n),-a[u]*b[v],out)
    return dict(out)


def make_basis(n):
    pos = {}
    reps = []
    sizes = []
    for x in links(n):
        if x in pos:
            continue
        j = len(reps)
        reps.append(x)
        s = 0
        for k in range(n):
            y = rot(x,k,n)
            if y in pos:
                assert y==x
                break
            pos[y] = (j,k)
            s += 1
        sizes.append(s)
    cols = []
    for x in reps:
        cols.append([(j,k,int(c)) for y,c in action(x,n).items()
                     for j,k in [pos[y]] if c])
    return reps,sizes,pos,cols


def momentum(n,basis,k):
    import numpy as np
    import scipy.sparse as sp
    reps,sizes,pos,cols = basis
    keep = {j:r for r,j in enumerate(i for i,u in enumerate(sizes) if k*u%n==0)}
    e = []
    rows = []
    c = []
    for j in keep:
        for y,l,b in cols[j]:
            if y not in keep:
                continue
            rows.append(keep[y])
            c.append(keep[j])
            e.append(b*np.exp(-2j*np.pi*k*l/n))
    h = sp.coo_matrix((e,(rows,c)),shape=(len(keep),)*2).tocsr()
    return h


def scan(n):
    import numpy as np
    import scipy.sparse.linalg as la
    import time
    start = time.perf_counter()
    z = make_basis(n)
    print('basis',n,len(z[2]),len(z[0]),'seconds',time.perf_counter()-start,flush=True)
    for k in range(n//2+1):
        a = momentum(n,z,k)
        ns = a.shape[0]
        if not ns:
            continue
        if ns<100:
            w = np.linalg.eigvals(a.toarray())
        else:
            v = np.random.default_rng(123).normal(size=ns)
            w = la.eigs(a, k=6, which='LR',return_eigenvectors=False,v0=v)
        print(k,ns,'max imag',np.max(np.abs(w.imag)),'E',sorted(4*n-w.real/2)[:4],
              'sum',np.abs(a).sum(axis=1).max(),np.abs(a).sum(axis=0).max(),flush=True)
    print('seconds',time.perf_counter()-start,flush=True)


if __name__ == '__main__':
    for n in [4,6,8,10]:
        scan(n)
