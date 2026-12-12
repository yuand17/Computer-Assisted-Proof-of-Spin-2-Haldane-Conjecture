"""Check the D137 heat moments by compression and a separate complement test.

Only the freely specified trial and checks/coupling.py are read.  No old
spectra or log data enter this verifier.  Linux, one CPU, assertions enabled.
Use --pilot for a partial check.  --pure uses int64 for dense integer dots
as well as sparse products.  See PRESSURE.md for the proof and bounds.
"""
import argparse
import hashlib
import math
import os
from pathlib import Path
from fractions import Fraction as F
import resource
import sys
from time import perf_counter

if not __debug__:
    raise RuntimeError("Enable assertions")
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np
import scipy
from scipy import sparse
from scipy.linalg import cholesky, eigh
from scipy.linalg.blas import dsyrk

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks"))
from coupling import data, sectors, FILE, DEN

D = 1 << 45       # rounded operators and energy centers
T = 1 << 51       # trial columns
B = 1 << 21       # coarse Gram and complement witnesses
U = 1 << 120      # heat weights
K = F("4.76124821542906")
RADIUS = F(1, 2_000_000_000)
assert DEN == D and D == 8*B**2
assert 5001*F(1,D) + 2*F(1,10**10)/F(9,10) < RADIUS
assert F(1,8) + F(5000,2*B**2) + 16*F(5000,2*B)**2 < F(1,4)
assert (F(9,10)+F(5000,2*B))**2 < F(9,10)
# The pinned checkout uses LF. The original proposal ended with CRLF.
assert hashlib.sha256(FILE.read_bytes().replace(b"\r\n",b"\n")).hexdigest() == (
    "913b8581113ed20bdfc757ab09877d3dd96d50064c1fcf6e6cb52c1e0bd7e457")
js, _, _ = data()
assert len(js) == 27 and min(js) >= 0 and max(js) <= 5
assert sum(2*j+1 for j in js) == 137

def integer(a, scale, bound):
    assert a.dtype == np.float64 and np.isfinite(a).all()
    assert np.max(np.abs(a), initial=0.) <= bound
    return np.rint(a*scale).astype(np.int64, order="C")

def rowcheck(a):
    assert a.dtype == np.int64 and max(a.shape) <= 5000
    assert 5000*(16*B)**2 < 2**63
    assert int(np.min(a, initial=0)) >= -16*B and int(np.max(a, initial=0)) <= 16*B
    assert np.max(np.einsum("ij,ij->i",a,a), initial=0) <= 128*B**2 < 2**53

def cross(a, b, pure):
    # rowcheck was applied to both operands. Cauchy bounds every partial dot.
    if pure:
        return a @ b.T
    return (a.astype(np.float64) @ b.astype(np.float64).T).astype(np.int64)

def gram(z, pure):
    rowcheck(z)
    rowcheck(z.T)
    if z.shape[1] == 0:
        return 0
    a = cross(z.T, z.T, pure)
    a.flat[::len(a)+1] -= B*B
    assert 5000*129*B**2 < 2**63
    g = int(np.max(np.sum(np.abs(a), axis=1)))
    assert 10*g < B**2
    return g

def residual(h, y, e):
    # Scale G times Y by D*T. Discard 45 binary digits from right
    # to left, always rounding down in base 512, leaving scale 2**51.
    assert int(np.max(abs(h).sum(axis=1))) <= 64*D
    assert int(np.max(np.abs(e),initial=0)) <= 8*D
    assert (72*512+73)*D < 2**63
    assert np.max(np.abs(y),initial=0) <= 2*T
    acc = 0
    for i in range(0,len(e),32):
        v = y[:,i:i+32].copy()
        lam = e[i:i+32]
        w = np.zeros_like(v)
        for _ in range(5):
            x = v % 512
            v //= 512
            w += h@x - x*lam
            w //= 512
        assert np.max(np.abs(v)) <= 128
        w += h@v - v*lam
        r = np.maximum(-w, w+1)
        assert np.max(r) < 2**18 and 5000*32*2**36 < 2**63
        acc += int(np.sum(r*r))
    assert acc*10**20 < T*T, acc
    return acc

def complement(h,z,pure):
    n,k = z.shape
    if k == n:
        return 0
    # Select a witness for H + 16 ZZ^* - 5.25 I.
    m = h.astype(float).toarray(order="F")
    m /= D
    m[np.diag_indices(n)] -= 5.25
    if k:
        m = dsyrk(16., z.astype(float,order="F")/B, beta=1.,
                  c=m, lower=1, overwrite_c=1)
    l = cholesky(m, lower=True, overwrite_a=True, check_finite=False)
    del m
    f = integer(l,B,16)
    del l
    rowcheck(f)
    # Max absolute row sum of the signed difference on grid 1/B**2.
    assert (64+1+6+16*128+128)*B**2 < 2**63
    worst = 0
    for a in range(0,n,192):
        b = min(n,a+192)
        q = (h[a:b].toarray()+4)//8
        q[np.arange(b-a),np.arange(a,b)] -= (21*B**2)//4
        if k:
            q += 16*cross(z[a:b],z,pure)
        q -= cross(f[a:b],f,pure)
        assert np.max(np.abs(q)) < B**2 and 5000*B**2 < 2**63
        worst = max(worst,int(np.max(np.sum(np.abs(q),axis=1))))
    assert 8*worst < B**2, worst
    return worst

def expminus(x):
    """Enclose exp(-x) on an integer grid 1/U for |x| <= 64."""
    assert isinstance(x,F) and abs(x) <= 64
    a,b = abs(x.numerator), 512*x.denominator
    assert 8*a <= b
    l=h=s=t=U
    for k in range(1,21):
        s = (s*a)//(b*k)
        t = -((-t*a)//(b*k))
        l += s
        h += t
    h += 2*(-((-t*a)//(21*b)))
    for _ in range(9):
        l,h = l*l//U, -((-h*h)//U)
    if x > 0:
        l,h = U*U//h, -((-U*U)//l)
    assert 0 < l <= h
    return l,h

def heat(e,n):
    lo,hi = 0,(n-len(e))*expminus(F(40))[1]
    for j in e:
        a,b = expminus(F(8*int(j),D))
        lo += a
        hi += b
    return lo,hi

def check(h,c,pure):
    n = h.shape[0]
    assert h.shape==(n,n) and 1<=n<=5000 and h.dtype==np.int64
    assert int(np.max(np.diff(h.indptr)))<=256
    assert np.max(np.abs(h.data),initial=0)<50*D
    assert 256*50*D<2**63 and int(np.max(abs(h).sum(axis=1)))<50*D
    shift = round((c*K+F("4.7612"))*D)
    h = h+shift*sparse.eye(n,format="csr",dtype=np.int64)
    assert h.dtype==np.int64 and (h-h.T).nnz==0
    assert int(np.max(abs(h).sum(axis=1))) <= 64*D
    a = h.astype(float).toarray(order="F")
    a /= D
    vals,u = eigh(a,subset_by_value=(-80.,5.5),driver="evr",
                  overwrite_a=True,check_finite=False)
    del a
    assert u.shape == (n,len(vals)) and 0 <= len(vals) <= n
    e = integer(vals,D,8)
    y = integer(u,T,2)
    del u
    z = (y+(T//B)//2)//(T//B)
    g = gram(z,pure)
    r = residual(h,y,e)
    m = complement(h,z,pure)
    return len(e),g,r,m,heat(e,n)

def scaled(x,upper=False):
    s = 10**15
    k = math.ceil(x*s) if upper else math.floor(x*s)
    return str(k)+"e-15"

def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pure",action="store_true")
    parser.add_argument("--pilot",action="store_true")
    args = parser.parse_args()
    t = perf_counter()
    print("PID",os.getpid(),"Python",sys.version.split()[0],"NumPy",np.__version__,
          "SciPy",scipy.__version__,"pure",args.pure,"pilot",args.pilot,flush=True)
    moments = []
    seen = set()
    count = cols = 0
    for c in range(3):
        a=b=dim=0
        for j,p,h in sectors(data(),c):
            key = f"{c}.{j}.{p}"
            if args.pilot and key not in {"0.0.1","1.0.0","2.3.-1"}:
                continue
            assert key not in seen and 0<=j<=14
            seen.add(key)
            n = h.shape[0]
            k,g,r,m,(lo,hi) = check(h,c,args.pure)
            a += (2*j+1)*lo
            b += (2*j+1)*hi
            dim += (2*j+1)*n
            count += n
            cols += k
            rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
            print(key,n,k,g,r,m,round(perf_counter()-t,3),rss,flush=True)
        if not args.pilot:
            assert dim == 137**2*5**c
            pad = 1-8*RADIUS
            moments.append((F(a,U)*pad,F(b,U)/pad))
    if args.pilot:
        assert len(seen)==3
        print("Pilot only")
        return
    assert len(seen)==63 and count==67399
    for k,(a,b) in enumerate(moments):
        assert 0<a<=b
        print("M",k,scaled(a),scaled(b,True))
    l = moments[1][0]/moments[0][1]
    h = moments[1][1]/moments[0][0]
    v = moments[2][1]/moments[0][0]-l*l
    print("mean lower, upper, variance upper",scaled(l),scaled(h,True),scaled(v,True))
    assert F("1.01626")<l<=h<F("1.016267") and 0<v<F(".000097")
    print("PASS",len(seen),"blocks,",cols,"columns,",count-cols,"omitted by the complement test")

if __name__ == "__main__":
    run()
