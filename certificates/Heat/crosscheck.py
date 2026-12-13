"""Independent raw-basis trace tests and integer-kernel negative controls."""
import os
for key in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"]:
    os.environ[key] = "1"
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
from time import perf_counter
import argparse
import json

import numpy as np
import blocks as b
import verify as v

if not __debug__:
    raise RuntimeError("Do not use python -O")


def kernel():
    """Use arbitrary precision Python object matrices for all expected results."""
    import measure as m
    rng = np.random.default_rng(2571)
    B, D, T = m.B, m.D, m.T
    checks = bad = 0
    for n, k in [(1, 0), (2, 1), (7, 7), (16, 3), (31, 0), (32, 2), (67, 31), (129, 96)]:
        for real in (0, 1):
            def noise(shape, bound):
                return rng.integers(-bound, bound+1, shape, dtype=np.int32)
            def parts(r, i):
                if real:
                    i.fill(0)
                return np.ascontiguousarray(r), np.ascontiguousarray(i)
            def outer(x, y):
                x, y = x.astype(object), y.astype(object)
                return x@x.T+y@y.T, y@x.T-x@y.T

            zr, zi = parts(noise((n, k), B//8), noise((n, k), B//8))
            lr, li = parts(np.tril(noise((n, n), B//32)), np.tril(noise((n, n), B//32)))
            lr[np.diag_indices(n)] += 3*B
            g, h = outer(lr, li)
            x, y = outer(zr, zi)
            tau = 3*D+1
            e1, e2 = parts(noise((n, n), 1 << 18), noise((n, n), 1 << 18))
            e1, e2 = e1+e1.T, e2-e2.T
            a = (g-16*x)*16+e1+np.eye(n, dtype=np.int64)*tau
            c = (h-16*y)*16+e2
            p = np.arange(0, n*n+1, n, dtype=np.int32)
            idx = np.tile(np.arange(n, dtype=np.int32), n)
            csr = p, idx, a.astype(np.int64).ravel(), c.astype(np.int64).ravel()
            observed = m.LIB.certify_defect(real, n, k, *csr, tau, zr, zi, lr, li)
            expected = int((np.abs(e1)+np.abs(e2)).sum(axis=1).max())
            assert observed == expected
            if n > 1:
                lr[0, 1] = 1
                assert m.LIB.certify_defect(real, n, k, *csr, tau, zr, zi, lr, li) < 0
                lr[0, 1] = 0
                bad += 1
            assert m.LIB.certify_defect(real, n, k, *csr, tau-2*D, zr, zi, lr, li) < 0
            bad += 1
            checks += 1
            if not k:
                continue

            # Such vectors need not be orthogonal, only tested individually.
            a = e1+np.eye(n, dtype=np.int64)*tau
            c = e2.astype(np.int64)
            csr = p, idx, a.ravel(), c.ravel()
            r, s = parts(noise((n, k), 1 << 22), noise((n, k), 1 << 22))
            r = r.astype(np.int64)+T*np.eye(n, k, dtype=np.int64)
            s = s.astype(np.int64)
            lam = tau+np.arange(k, dtype=np.int64)
            out = np.zeros(k, dtype=np.int64)
            assert m.LIB.certify_residual(n, k, *csr, r, s, lam, out) == 0
            a, c, r0, s0 = (u.astype(object) for u in [a, c, r, s])
            rr, ss = a@r0-c@s0-r0*lam, a@s0+c@r0-s0*lam
            target = sum(((abs(x)+D-1)//D)**2 for x in [rr, ss]).sum(axis=0)
            assert target.tolist() == out.tolist()
            r[:, 0] = s[:, 0] = 0
            assert m.LIB.certify_residual(n, k, *csr, r, s, lam, out) < 0
            bad += 1
            checks += 1
    print("integer kernel comparisons", checks, "deliberate rejections", bad, flush=True)


def local_arrays(boundary):
    """Traces at fixed input magnetic weight and Gram of operator columns.

    Return Laurent coefficients in total magnetization. I,Q,Z act at fixed
    weight. +/- are mutually orthogonal to these and to each other because
    their target weights differ. Compute the latter by squaring the defining
    commutator, without the closed form for the reduced raising matrix.
    """
    js, q, c = boundary
    gram = defaultdict(lambda: defaultdict(F))
    def zsq(i, k, m):
        if abs(m) > min(i, k):
            return 0
        return m*m if i == k else max(i, k)**2-m*m

    for a, k in enumerate(js):
        for m in range(-k, k+1):
            for t, i in enumerate(js):
                if abs(m) <= i:
                    g = q.get((a, t), 0)
                    f = c.get((a, t), 0)
                    d = {"I": int(a == t), "Q": g, "Z": f*m if i == k else 0}
                    for x, y in product(d, repeat=2):
                        if x == y == "Z":
                            gram[x, y][m] += f*f*zsq(i, k, m)
                        else:
                            gram[x, y][m] += d[x]*d[y]
                if (a, t) not in c or abs(m+1) > i:
                    continue
                r = (k-m)*(k+m+1)*zsq(i, k, m+1)
                s = (i-m)*(i+m+1)*zsq(i, k, m)
                # For adjacent integral weights m,m+1, the two z factors
                # have nonnegative product even for equal-spin couplings.
                v = isqrt(r*s)
                assert v*v == r*s
                square = (r+s-2*v)*c[a, t]**2
                gram["+", "+"][m] += square
                gram["-", "-"][m+1] += square
    return {k: dict(p) for k, p in gram.items()}


def raw_moments(sites, shift, periodic=False):
    def term(*pairs):
        x = ["I"]*len(sites)
        for index, op in pairs:
            x[index] = op
        return tuple(x)

    terms = []
    identity = term()
    if not periodic:
        terms.extend([(shift, identity), (1, term((0, "Q"))), (1, term((-1, "Q")))])
    for i in range(len(sites) if periodic else len(sites)-1):
        j = (i+1) % len(sites)
        terms.extend([(1, term((i, "Z"), (j, "Z"))),
                      (F(1, 2), term((i, "+"), (j, "-"))),
                      (F(1, 2), term((i, "-"), (j, "+")))])
    def inner(left, right):
        out = defaultdict(F)
        for (x, ops), (y, hits) in product(left, right):
            if any((p, q) not in g for g, p, q in zip(sites, ops, hits)):
                continue
            cur = {0: x*y}
            for g, p, q in zip(sites, ops, hits):
                nxt = defaultdict(F)
                for m, a in cur.items():
                    for n, w in g[p, q].items():
                        if a and w:
                            nxt[m+n] += a*w
                cur = nxt
            for m, t in cur.items():
                out[m] += t
        return out
    return inner([(1, identity)], terms), inner(terms, terms)


def data(path):
    obj = json.loads(Path(path).read_bytes())
    def read(k):
        return {(i, j): F(x, obj["scale"]) for a, b, x in obj[k]
                for i, j in [(a, b), (b, a)]}
    return obj["virtual_spins"], read("q"), read("c")


def checksums(csr):
    p, idx, a, c = csr
    n = len(p)-1
    diagonal = np.repeat(np.arange(n), np.diff(p)) == idx
    # Python int is necessary for these sums and squares.
    tr = sum(map(int, a[diagonal]))
    norm = sum(t*t for vec in [a, c] for t in map(int, vec))
    total = sum(abs(t) for vec in [a, c] for t in map(int, vec))
    return tr, norm, n, 2*total+2*n*n


def compare(parts, raw_tr, raw_norm):
    tr, norm, err1, err2 = map(sum, zip(*parts))
    assert abs(tr-b.D*raw_tr) <= err1
    assert abs(norm-b.D**2*raw_norm) <= err2


def audit_all(boundary, archive):
    start = perf_counter()
    hashes = {tuple(row["key"]): row["matrix_sha256"] for row in v.records(archive)}
    assert hashes.keys() == v.dimensions().keys()
    def matrix(key, csr):
        observed = sha256(b"".join(u.tobytes() for u in csr)).hexdigest()
        assert observed == hashes.pop(key)
        return checksums(csr)

    spin = local_arrays(([2], {}, {(0, 0): F(1)}))
    aux = local_arrays(data(boundary))
    sides = [b.side(b.read_boundary(boundary), grown) for grown in (False, True)]
    for count, jmax in enumerate([10, 12, 14]):
        tr, norm = raw_moments([aux]+[spin]*count+[aux], F("4.7612")+count*v.K)
        for j in range(jmax+1):
            parts = [matrix(("a", count, j, p), b.auxiliary(sides, count, j, p))
                     for p in [-1, 0, 1] if ("a", count, j, p) in hashes]
            # Weight j minus weight j+1 isolates one copy per spin-j multiplet.
            compare(parts, tr[j]-tr[j+1], norm[j]-norm[j+1])
        print("auxiliary trace and squared trace matched c", count,
              "seconds", round(perf_counter()-start, 2), flush=True)

    # Twists and Marshall signs disappear from the raw trace. In H^2
    # every off-diagonal hop is paired only with its complex conjugate.
    tr, norm = raw_moments([spin]*8, F(0), periodic=True)
    for m in range(-16, 17):
        orbits = b.physical_orbits(m)
        for angle in v.ANGLES:
            parts = [matrix(("p", m, angle, k), b.ring(orbits, angle, k))
                     for k in range(8) if ("p", m, angle, k) in hashes]
            compare(parts, tr[m], norm[m])
        print("physical five angles matched m", m, "seconds",
              round(perf_counter()-start, 2), flush=True)
    assert not hashes
    print("PASS matrix hashes and raw Tr H, Tr(H^2) for all 1313 blocks grouped by spin or charge")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("boundary", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--no-kernel", action="store_true")
    options = parser.parse_args()
    if not options.no_kernel:
        kernel()
    audit_all(options.boundary, options.archive)
