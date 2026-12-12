"""Real, exact-dyadic Lyapunov bounds for the ten-site physical singlets."""
import gc
import json
import math
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
import scipy.linalg as sl
import scipy.sparse as sp
import scipy.sparse.linalg as la

import link_singlet as links
from warm6 import atan_inv

TRIG = 1 << 63
D = 1 << 51
Q = 1 << 23
THETA = 1000
BOUND = 164


@lru_cache(None)
def phase(k,n):
    """Integer cos, sin scaled by TRIG, each erring by <2."""
    assert n%2 == 0
    k = k%(2*n)
    i,t = divmod(k,n//2)
    a,b = atan_inv(5)
    c,d = atan_inv(239)
    lo,hi = 16*a-4*d,16*b-4*c
    x = F(math.floor(lo*10**24)*t,n*10**24)
    assert 0 <= x < 2 and abs(x-hi*t/n) < F(2,10**24)
    assert F(2**32,math.factorial(32))+F(2,10**24) < F(1,TRIG)
    c,s = [math.floor(TRIG*sum((-1)**j*x**(2*j+v)/math.factorial(2*j+v)
                               for j in range(16))) for v in range(2)]
    for _ in range(i):
        c,s = -s,c
    return c,s


def raw_real(n,basis,k):
    """Complex conjugation after reflection gives a real orbit basis."""
    reps,sizes,pos,cols = basis
    keep = {j:r for r,j in enumerate(i for i,u in enumerate(sizes) if k*u%n==0)}
    mirror = {j:pos[links.mirror(reps[j],n)] for j in keep}
    assert all(mirror[l]==(j,s) for j,(l,s) in mirror.items())
    mat = [dict() for _ in keep]

    def add(i,j,c,weight):
        row = mat[keep[i]]
        a,b = row.get(keep[j],(0,0))
        row[keep[j]] = (a+c,b+2*abs(weight))

    for j in keep:
        jr,sj = mirror[j]
        for y,l,w in cols[j]:
            if y not in keep:
                continue
            yr,sy = mirror[y]
            if yr<y:
                continue
            a,b = phase(k*(sy-sj-2*l),n)
            add(y,min(j,jr),w*a,w)
            if jr != j:
                sign = 1 if j<jr else -1
                add(y,max(j,jr),-sign*w*b,w)
            if yr != y:
                add(yr,min(j,jr),w*b,w)
                if jr != j:
                    add(yr,max(j,jr),sign*w*a,w)
    return mat


def float_matrix(mat,den):
    n = len(mat)
    vals,rows,cols = [],[],[]
    for i,row in enumerate(mat):
        for j,(v,_) in row.items():
            vals.append(v/den)
            rows.append(i)
            cols.append(j)
    return sp.coo_matrix((vals,(rows,cols)),shape=(n,n)).tocsr()


def balanced(mat):
    a = float_matrix(mat,TRIG)
    scale = np.ones(a.shape[0])
    for _ in range(9):
        b = a.multiply(scale[:,None]).multiply(1/scale).tocsr()
        scale *= (np.array(abs(b).sum(axis=0)).ravel()/
                  np.array(abs(b).sum(axis=1)).ravel())**0.5
    s = [round(2**12*x/min(scale)) for x in scale]
    assert min(s)>0
    for i,row in enumerate(mat):
        for j,(v,e) in row.items():
            t = TRIG*s[j]
            z = v*D*s[i]//t
            err = 1 + (e*D*s[i]+t-1)//t
            row[j] = (z,err)
    return mat


def propose(mat,rank=8):
    a = float_matrix(mat,D)
    n = len(mat)
    w,x = la.eigs(a,k=rank,which='LR',v0=np.random.default_rng(557).normal(size=n))
    assert np.max(np.abs(w.imag)) < 1e-6
    # Euclidean basis of an approximate right invariant subspace.
    x = x.real
    q,r = np.linalg.qr(x,mode='reduced')
    y = np.linalg.inv(r)
    h = -((a+a.T)/2).toarray(order='F')
    h.ravel(order='F')[::n+1] += BOUND
    h = sl.blas.dsyrk(THETA,q,beta=1.,c=h,lower=1,overwrite_c=1)
    h,info = sl.lapack.dpotrf(h,lower=1,clean=1,overwrite_a=1)
    assert info==0, info
    h *= Q
    np.rint(h,out=h)
    ll = np.array(h,dtype=np.int64,order='C')
    del h
    def rnd(a,d):
        return np.rint(a*d).astype(np.int64)
    return rnd(x,D), rnd(w.real,D), rnd(q,Q), rnd(y,D), ll


def check_grams(x,w,u,y):
    n,p = x.shape
    v = x.astype(object)
    a = v.T @ v
    # Exact unpivoted Sylvester test.
    a = 256*a-D*D*np.eye(p,dtype=object)
    d = 1
    for _ in range(p):
        s = a[0,0]
        assert type(s) is int and s>0
        z = s*a[1:,1:]-a[1:,:1]*a[:1,1:]
        assert not np.any(z%d)
        a = z//d
        d = s
    assert all(type(v) is int for v in w.tolist())
    # ||U-XY||_F < 1/1000, with scale-correct denominator D^2.
    r = v @ y.astype(object)-u.astype(object)*(D*D//Q)
    assert sum(k*k for k in r.flat)*10**6 < D**4


def check_norms(mat,x,w):
    n = len(mat)
    v = x.tolist()
    eigen = w.tolist()
    cols = [0]*n
    maxrow = 0
    err = 0
    loss = 0
    for i,row in enumerate(mat):
        maxrow = max(maxrow,sum(abs(z)+t for z,t in row.values()))
        for j,(z,t) in row.items():
            cols[j] += abs(z)+t
        err += sum(t for z,t in row.values())
        for k,r in enumerate(eigen):
            mid = sum(z*v[j][k] for j,(z,t) in row.items())-v[i][k]*r
            radius = sum(t*abs(v[j][k]) for j,(_,t) in row.items())
            loss += (abs(mid)+radius)**2
    assert maxrow*max(cols) < (1000*D)**2
    assert err*10000 < D
    assert loss*10**22 < D**4, float(loss**0.5/D**2)
    return loss


def check_complement(mat,u,ll):
    n,p = u.shape
    assert ll.shape == (n,n) and ll.dtype == u.dtype == np.int64
    assert np.all((ll>=-64*Q)&(ll<=64*Q))
    assert np.all((u>=-Q)&(u<=Q))
    assert 16*(64*Q)**2 < 2**63
    norms = [0]*n
    for j in range(0,n,16):
        part = (ll[:,j:j+16]**2).sum(axis=1).tolist()
        norms = [a+b for a,b in zip(norms,part)]
    assert max(norms) < 4096*Q**2
    assert (4096+p*THETA+BOUND+10000)*Q**2 < 2**63
    assert all(not np.any(row[i+1:]) for i,row in enumerate(ll))
    a = D
    b = Q*Q
    rows = [[] for _ in mat]
    for i,col in enumerate(mat):
        for j,(k,_) in col.items():
            rows[i].append((j,(k*b)//(2*a)))
            rows[j].append((i,(k*b)//(2*a)))
    worst = 0
    for start in range(0,n,128):
        end = min(n,start+128)
        # Compare the lower triangle only. The residual is symmetric.
        f = ll[start:end,:end] @ ll[:end,:end].T
        f -= THETA*(u[start:end] @ u[:end].T)
        for i in range(start,end):
            r = f[i-start]
            r[i] -= b*BOUND
            for j,k in rows[i]:
                if j<end:
                    r[j] += k
        worst = max(worst,int(np.max(np.abs(f))))
    worst += 2  # two directed floors, at most one count each
    assert 2*n*worst < Q*Q, (n*worst/Q**2)
    return worst


def one(k,basis):
    mat = balanced(raw_real(10,basis,k))
    x,w,u,y,ll = propose(mat)
    n = len(mat)
    check_grams(x,w,u,y)
    loss = check_norms(mat,x,w)
    worst = check_complement(mat,u,ll)
    centers = sorted(w.tolist(),reverse=True)
    assert all(abs(2*z-333*D)*10**6 > D for z in centers)
    assert sum(2*z>333*D for z in centers) == int(k in (0,5))
    if k in (0,5):
        lo,hi = ((-47948446,-47948445) if k==0 else (-43504661,-43504660))
        m = 40-F(centers[0],2*D)
        assert F(lo,10**6)+F(1,10**7)<m<F(hi,10**6)-F(1,10**7)
    out = dict(k=k,dimension=n,eigen_centers=centers,
               residual_scaled_squared=loss, max_factor_error_scaled=worst)
    return out


def run():
    basis = links.make_basis(10)
    out = []
    for k in range(6):
        out.append(one(k,basis))
        gc.collect()
    assert sum(a['dimension']*(1 if a['k'] in (0,5) else 2) for a in out)==19845
    # Homotopy radius with gap to the complement greater than one.
    assert 16*1001*10**7 < 2*10**11
    return dict(scale=D,factor_scale=Q,sectors=out,
                E0_microunits=[-47948446,-47948445],
                Es_microunits=[-43504661,-43504660],
                g_microunits=[4443784,4443786])


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
