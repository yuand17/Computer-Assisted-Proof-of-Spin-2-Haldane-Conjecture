"""Fresh interval assembly and integer spectral certificates.

Floating eigensolvers and Cholesky provide proposals only. The pass/fail
inequalities compare the actual integer witnesses. Run with Python >=3.10
and assertions enabled. See README.md for the proof and commands.
"""
import os
for key in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"]:
    os.environ[key] = "1"
import argparse
import ctypes as ct
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from time import perf_counter
import json
import resource
import sys

import numpy as np
import scipy
from scipy import linalg, sparse
from scipy.sparse.linalg import eigsh
import blocks as b

if not __debug__:
    raise RuntimeError("Do not use python -O")
LIB = ct.CDLL(str(Path(__file__).with_name("rigorous.so").resolve()))
ptr = np.ctypeslib.ndpointer
P32 = ptr(dtype=np.int32, flags="C_CONTIGUOUS,ALIGNED")
P64 = ptr(dtype=np.int64, flags="C_CONTIGUOUS,ALIGNED")
LIB.certify_defect.argtypes = [ct.c_int]*3+[P32, P32, P64, P64, ct.c_int64]+[P32]*4
LIB.certify_defect.restype = ct.c_int64
LIB.certify_residual.argtypes = [ct.c_int]*2+[P32, P32]+[P64]*6
LIB.certify_residual.restype = ct.c_int
T, B, D = 1 << 51, 1 << 23, b.D
assert D == 1 << 50 and D == 16*B*B
RADIUS = F(1, 10**10)
A_ERROR = F(2*5000, D)
assert A_ERROR < RADIUS/2


def integral(x, grid, limit, dtype):
    assert np.isfinite(x).all() and np.max(np.abs(x), initial=0) <= limit
    assert grid*limit <= np.iinfo(dtype).max
    return np.ascontiguousarray(np.rint(x*grid), dtype=dtype)


def proposals(csr, physical):
    p, i, a, c = csr
    n = len(p)-1
    complex_data = bool(np.any(c))
    data = (a.astype(float)+1j*c if complex_data else a.astype(float))/D
    h = sparse.csr_matrix((data, i, p), shape=(n, n))
    if physical:
        # No proposed spectral data files are read.
        if n <= 32:
            values, y = linalg.eigh(h.toarray())
        else:
            init = np.random.default_rng(20261213).standard_normal(n)
            values, y = eigsh(h, k=6, which="SA", v0=init, tol=0)
        order = values.argsort()
        values, y = values[order], y[:, order]
        k = int((values < -35.5).sum())
        assert k < len(values)
        cap = min(-35.48, (values[k]-35.5)/2)
        tau = round(float(cap)*D)
    else:
        # Pick a gap in a window. This does not assume the proposed list is
        # complete. The integer positivity proof supplies its own count.
        values, y = linalg.eigh(h.toarray(order="F"), subset_by_value=(-128., 6.5),
                                driver="evr", overwrite_a=True)
        bounds = np.r_[5.05, values[(values > 5.05) & (values < 5.8)], 5.8]
        ix = int(np.argmax(np.diff(bounds)))
        tau = int(np.rint(D*(bounds[ix+1]+bounds[ix])/2.0))
        k = int((values < tau/D).sum())
    assert 0 <= k <= n and abs(tau) <= 128*D
    y = y[:, :k].copy()
    vals = integral(values[:k], D, 128, np.int64)
    assert vals.shape == (k,) and y.shape == (n, k)
    return h, vals, y, tau, not complex_data


def measure(csr, physical):
    n = len(csr[0])-1
    h, vals, y, tau, real = proposals(csr, physical)
    k = len(vals)
    yr, yi = (integral(v, T, 2, np.int64) for v in (y.real, y.imag))
    rsq = np.zeros(k, dtype=np.int64)
    assert LIB.certify_residual(n, k, *csr, yr, yi, vals, rsq) == 0
    maxsq = int(rsq.max(initial=0))
    assert (RADIUS-A_ERROR)**2 > F(2*maxsq, T*T), (maxsq, vals)
    centers = [F(int(v), D) for v in vals]
    assert all(u+2*RADIUS < v for u, v in zip(centers, centers[1:]))

    zr, zi = (integral(v, B, 2, np.int32) for v in (y.real, y.imag))
    z = (zr.astype(float) if real else zr.astype(float)+1j*zi)/B
    guess = h.toarray(order="F")
    guess[np.diag_indices(n)] -= tau/D
    if k:
        rank_update = linalg.blas.dsyrk if real else linalg.blas.zherk
        guess = rank_update(16., np.asfortranarray(z), beta=1., c=guess,
                            lower=1, overwrite_c=1)
    L = linalg.cholesky(guess, lower=True, overwrite_a=True, check_finite=False)
    lr, li = (integral(v, B, 16, np.int32) for v in (L.real, L.imag))
    assert lr.shape == li.shape == (n, n)
    assert yr.shape == yi.shape == zr.shape == zi.shape == (n, k)
    del guess, L
    defect = LIB.certify_defect(int(real), n, k, *csr, tau, zr, zi, lr, li)
    assert 0 <= defect < D, defect
    omitted = F(tau-defect, D)-A_ERROR
    assert omitted > (F("-35.5") if physical else F(5)), (omitted, tau, defect)
    assert not centers or centers[-1]+RADIUS < omitted
    if physical:
        assert all(x+RADIUS < F("-35.5")-F(1, 1 << 20) for x in centers)
    return dict(n=n, rank=k, tau=tau, l1defect=defect, maxsq=maxsq,
                centers=vals.tolist(), omitted_num=omitted.numerator,
                omitted_den=omitted.denominator,
                matrix_sha256=sha256(b"".join(u.tobytes() for u in csr)).hexdigest())


def keys():
    for c, jmax in enumerate((10, 12, 14)):
        for j in range(jmax+1):
            for parity in ((0,) if c == 1 else (-1, 1)):
                if j == jmax and parity == -1:
                    continue
                yield "a", c, j, parity
    for m in sorted(range(-16, 17), key=lambda x: (abs(x), -x)):
        for j in (0, 6, 10, 12, 15):
            for k in range(1 if abs(m) == 16 else 8):
                yield "p", m, j, k


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("boundary")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--pilot", action="store_true")
    parser.add_argument("--only")
    args = parser.parse_args()
    assert 0 <= args.shard < args.shards
    print("pid", os.getpid(), "python", sys.version.split()[0],
          "numpy", np.__version__, "scipy", scipy.__version__, args, flush=True)
    args.directory.mkdir(exist_ok=True, parents=True)
    start = perf_counter()
    b.test_vector()
    boundary = b.read_boundary(args.boundary)
    sides = [b.side(boundary, grown) for grown in (False, True)]
    allkeys = list(keys())
    assert len(allkeys) == 1313
    previous, orbits = None, None
    count = 0
    for serial, key in enumerate(allkeys):
        label = ".".join(map(str, key))
        if args.only and args.only != label:
            continue
        if args.pilot and label not in ("p.0.6.0", "a.2.3.-1"):
            continue
        if serial % args.shards != args.shard:
            continue
        print("start", label, flush=True)
        kind, x, j, z = key
        physical = kind == "p"
        begin = perf_counter()
        if physical:
            if previous != x:
                orbits = b.physical_orbits(x)
                previous = x
            csr = b.ring(orbits, j, z)
        else:
            orbits = None
            csr = b.auxiliary(sides, x, j, z)
        matrix_sec = perf_counter()-begin
        record = measure(csr, physical)
        elapsed = perf_counter()-begin
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        record.update(key=key, matrix_sec=matrix_sec, elapsed=elapsed, peak_kib=peak)
        file = args.directory/(label+".json")
        file.write_text(json.dumps(record, sort_keys=True)+"\n", encoding="utf-8")
        count += 1
        print("pass", label, record["n"], record["rank"], record["maxsq"],
              record["l1defect"], round(matrix_sec, 3), round(elapsed, 3),
              "peak_kib", peak, flush=True)
    assert count
    print("PASS", count, "blocks", perf_counter()-start, flush=True)


if __name__ == "__main__":
    main()
