"""Six-site octahedral warm trace. Only the eigenpair proposals use floats."""
import itertools
import json
import math
from fractions import Fraction as F
from functools import lru_cache

import numpy as np

Q = 1 << 26          # matrix, eigenbasis and energy denominator
P = 1 << 52          # elementary phase and radical denominator
W = 1 << 110         # exponential denominator
T = 1 << 23          # exponential raising exponent
K = F(47607,10000)   # per-site shift
def octahedral():
    # Compute the multiplicities directly from every proper signed permutation.
    angles = {3:0, -1:6, 0:4, 1:3}  # matrix trace to twelfths of one turn
    counts = {v:0 for v in angles.values()}
    for p in itertools.permutations(range(3)):
        inv = sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        for s in itertools.product((-1,1),repeat=3):
            if (-1)**inv*math.prod(s) == 1:
                tr = sum(s[i] for i in range(3) if p[i]==i)
                counts[angles[tr]] += 1
    assert counts == {0:1,6:9,4:8,3:6}
    return counts.items()

ERROR = F(1,1000)


def atan_inv(x):
    a = sum(F((-1)**k, (2*k+1)*x**(2*k+1)) for k in range(32))
    return a, a+F(1,65*x**65)


@lru_cache(None)
def quadrant(k):
    """Dyadic cos and sin of k*pi/36. Each coordinate errs by at most 2/P."""
    assert 0 <= k < 18
    a,b = atan_inv(5)
    c,d = atan_inv(239)
    lo = 16*a-4*d
    hi = 16*b-4*c
    assert 3 < lo < hi < 4 and hi-lo < F(1,10**24)
    x = F((lo*10**24).__floor__()*k,36*10**24)
    assert abs(x-hi*k/36) < F(2,10**24)
    assert 0 <= x < 2
    v = [sum((-1)**j*x**(2*j+i)/math.factorial(2*j+i) for j in range(16))
         for i in range(2)]
    assert F(2**32,math.factorial(32))+F(2,10**24) < F(1,P)
    return tuple(math.floor(z*P) for z in v)


def phase(k):
    c,s = quadrant(k%18)
    for _ in range((k%72)//18):
        c,s = -s,c
    return c,s


@lru_cache(None)
def entry(radnum,radden,angle):
    # Absolute error < 2/Q per real or imaginary component.
    assert 0 <= radnum <= 64*radden
    g = math.isqrt((P*P*radnum)//radden)
    return tuple((a*g*Q)//(P*P) for a in phase(angle))


def ceildiv(a,b):
    return -((-a)//b)


def expup(x):
    """Integer upper on W exp(x), using (1-x/T)^(-T) and directed rounding."""
    z = 1 - x/T
    assert z > 0
    r = ceildiv(W*z.denominator,z.numerator)
    for _ in range(T.bit_length()-1):
        r = ceildiv(r*r,W)
    return r


def orbits():
    result = [[] for _ in range(13)]
    lookup = {}
    for u in itertools.product(range(5),repeat=6):
        if sum(u)<12 or u in lookup:
            continue
        y = u
        r = 0
        while y not in lookup:
            lookup[y] = (u,r)
            y = y[-1:]+y[:-1]
            r += 1
        assert y == u and 6%r == 0
        result[sum(u)-12].append((u,r))
    return result,lookup


def sector(words,lookup,k,angle):
    keep = [(x,r) for x,r in words if (r*k)%6 == 0]
    d = len(keep)
    pos = {x:(a,r) for a,(x,r) in enumerate(keep)}
    a = np.zeros((d,d),dtype=np.int64)
    b = np.zeros_like(a)
    for col,(x,rx) in enumerate(keep):
        for j in range(6):
            t = (j+1)%6
            a[col,col] += (x[j]-2)*(x[t]-2)*Q
            for left,right,sign in ((j,t,1),(t,j,-1)):
                u,v = x[left],x[right]
                if u==4 or v==0:
                    continue
                y = list(x)
                y[left] += 1
                y[right] -= 1
                rep,l = lookup[tuple(y)]
                if rep not in pos:
                    continue
                row,ry = pos[rep]
                num = rx*(4-u)*(u+1)*v*(5-v)
                re,im = entry(num,4*ry,(sign*angle-12*k*l)%72)
                a[row,col] += re
                b[row,col] += im
    return a,b


def bound(m):
    return int(np.abs(m).max())


def verify(a,b):
    n = len(a)
    assert 1 <= n <= 300
    assert int((np.abs(a)+np.abs(b)).sum(axis=1).max()) <= 256*Q
    assert int((np.abs(a)+np.abs(b)).sum(axis=0).max()) <= 256*Q
    # Floating point proposes arbitrary candidate centers and vectors only.
    h = (a+a.T+1j*(b-b.T))/(2*Q)
    e,v = np.linalg.eigh(h)
    er = np.rint(Q*e).astype(np.int64)
    u = np.rint(Q*v.real).astype(np.int64)
    w = np.rint(Q*v.imag).astype(np.int64)
    assert np.all((er>=-64*Q)&(er<=64*Q))
    assert np.all((u>=-Q)&(u<=Q)) and np.all((w>=-Q)&(w<=Q))
    assert (2*n+1)*Q*Q < 2**63 and (256+64)*Q*Q < 2**63
    gr = u.T @ u + w.T @ w - np.eye(n,dtype=np.int64)*(Q*Q)
    gi = u.T @ w - w.T @ u
    rr = a @ u - b @ w - u*er
    ri = a @ w + b @ u - w*er
    gram = 2*n*max(bound(gr),bound(gi))
    residual = 2*n*max(bound(rr),bound(ri))
    assert 100*gram <= Q**2
    # The ideal sector differs from the dyadic matrix by at most 168/Q.
    assert 1000*(residual+2*168*Q)*100 < 99*Q**2, (n, residual, gram)
    return [int(z) for z in er], gram, residual


def check():
    groups,lookup = orbits()
    out = dict(scale=W, denominator=Q, error=str(ERROR), shift=str(K))
    total = 0
    blocks = []
    for angle,mult in octahedral():
        tracesum = 0
        dim = 0
        maxg = maxr = maxd = count = 0
        for mag,words in enumerate(groups):
            for k in range(6):
                a,b = sector(words,lookup,k,angle)
                if len(a)==0:
                    continue
                es,g,r = verify(a,b)
                maxg = max(g,maxg)
                maxr = max(r,maxr)
                maxd = max(len(es),maxd)
                count += 1
                factor = 1 if mag==0 else 2
                dim += factor*len(es)
                tracesum += factor*sum(expup(-3*(F(z,Q)-ERROR+6*K)) for z in es)
        assert dim == 5**6
        blocks.append(dict(angle_twelfths=angle,multiplicity=mult,blocks=count,
                           physical_dimension=dim,largest_block=maxd,
                           max_gram_scaled=maxg,max_residual_scaled=maxr,
                           trace_upper_scaled=tracesum))
        total += mult*tracesum
    out.update(classes=blocks,octahedral_upper_scaled=ceildiv(total,24))
    assert total*100 < 147*24*W
    return out


if __name__ == '__main__':
    print(json.dumps(check(),indent=2))
