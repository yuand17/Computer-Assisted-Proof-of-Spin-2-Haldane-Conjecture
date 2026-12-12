"""Independent D988 posterior from the untrusted 37 column proposals.

Use one BLAS thread, assertions enabled, Python -B. Outputs are restricted
to a single named directory inside workers/relay2. The script never
updates the original proposal files or original matrix records.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import resource
import sys
import time
import numpy as np
import psutil
from scipy.linalg import cholesky

import balls
from balls import Ball, S, norm, cap, ceil_sqrt
from angular import ROOT, DIGEST, Geometry, tiles

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
COLUMNS = ROOT / "scratch/relay"
ONE = (1001*S+999)//1000
CLOCK = time.monotonic()


def log(*values):
    print(round(time.monotonic()-CLOCK, 2), *values,
          "peak_KiB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, flush=True)


def source_fingerprints():
    paths = (Path(__file__), HERE/"angular.py", HERE/"balls.py", HERE.parent/"local/magnetic.py")
    return {p.name:sha256(p.read_bytes()).hexdigest() for p in paths}


def proposed(v, n):
    path = COLUMNS / f"s{v[0]}e{v[1]}.npz"

    def define(x):
        assert x.dtype == np.float64 and np.isfinite(x).all()
        assert np.max(np.abs(x),initial=0) <= 1.001
        # Any clipping is part of defining these arbitrary dyadic columns.
        return np.rint(np.clip(x,-1,1)*S).astype(np.int64)

    with np.load(path, allow_pickle=False) as m:
        assert str(m["sha"]) == DIGEST
        y, lam, z = (define(m[key]) for key in ("X","lam","Z"))
    r, h = lam.size, z.shape[1]
    assert lam.shape == (r,) and y.shape == (n,r) and z.shape == (n,h)
    assert 0 <= h <= r <= min(300,n)
    assert all(36*S < 100*abs(int(x)) <= 100*S and
               (100*abs(int(x)) > 42*S) == (i<h) for i,x in enumerate(lam))
    return Ball(y), lam, Ball(z), sha256(path.read_bytes()).hexdigest()


def row_test(a):
    assert a.dtype == np.int32 and a.shape[1] <= 7500 and cap(a) <= 1 << 25
    for k in range(0,len(a),256):
        b = a[k:k+256].astype(np.int64)
        assert np.max((b*b).sum(axis=1)) <= 1 << 51


def dot32(a,b):
    # Checked rows give sum of absolute products <= 2**51.
    return balls.exact_dot(np.ascontiguousarray(a), np.ascontiguousarray(b))


def compression(t,y,lam):
    """Propose two triangular factors. Check full symmetric residuals.

    Test against the symmetrized dyadic low-rank correction. Each off-
    diagonal panel is counted twice in the squared Frobenius bound.
    """
    n,r = y.shape
    j = ((y+(1<<36)) >> 37).astype(np.int32)
    d = ((y.astype(object)*lam.astype(object)+(1<<98)) >> 99).astype(np.int32)
    row_test(j)
    row_test(d)
    # All float operations below only propose the two Gram factors.
    guess = t.astype(np.float64)/S
    if r:
        cols = y.astype(np.float64)/S
        guess -= (cols*(lam.astype(np.float64)/S)) @ cols.T
    errors = []
    for sign in (1,-1):
        a = np.array(guess,dtype=np.float64,order="F")
        a *= sign
        a.flat[::n+1] += 371/1024
        a = cholesky(a,lower=True,overwrite_a=True)
        assert np.max(np.abs(a)) <= 1
        np.rint(a * (1<<25),out=a)
        h = a.astype(np.int32)
        del a
        # Make the omitted entries mathematically zero by definition.
        for i,row in enumerate(h):
            row[i+1:] = 0
        row_test(h)
        err = 0
        for lo in range(0,n,256):
            hi = min(n, lo+256)
            sl = slice(lo,hi)
            # The residual below has units 2**(-51), not 2**(-50).
            m = 2*((t[sl,:hi]+2048) >> 12)
            if r:
                m -= dot32(d[sl],j[:hi].T)
                m -= dot32(j[sl],d[:hi].T)
            residual = sign*m - 2*dot32(h[sl,:hi],h[:hi,:hi].T)
            residual[np.arange(hi-lo),np.arange(lo,hi)] += 371 << 41
            err += 2 * norm(residual)**2
        bound = (ceil_sqrt(err)+1)//2
        assert bound*1000 < 1 << 50
        errors.append(bound)
    return errors


def by_column(x, lambdas):
    assert len(lambdas) == x.a.shape[1]
    return x.T.scale(Ball(lambdas[:,None])).T


def measure(g,v,sources):
    n = len(g.labels[v])
    assert 0 < n <= 7500
    y, lam, z, digest = proposed(v,n)
    r, h = len(lam), z.a.shape[1]
    log("building", v, "n r h", n, r, h)
    t = g.T(v)
    out = dict(v=list(v),d=n,r=r,h=h,tt=norm(t.a)+n,
               gram=0,res=0,sources=sources,proposal=digest,tensor=DIGEST)
    if r:
        gram = y.T.mul(y) - Ball(np.eye(r,dtype=np.int64)*S)
        out["gram"] = gram.n + gram.r
        assert out["gram"]*10**10 < S
        ty = t(y,ONE)
        residual = ty - by_column(y,lam)
        out["res"] = residual.n + residual.r
        assert 2*out["res"]*10**10 < S
    out["ll"] = compression(t.a,y.a,lam)
    log("compression",v,out["ll"],"gram",out["gram"],"res",out["res"])
    if not r:
        return out
    out.update({"lambda":lam.tolist(),"lambda_e":0})

    def save(name, x):
        out[name] = x.integers()
        out[name+"_e"] = x.r

    b, var, shared = tiles(g,v,y,ty)
    head = y.T.mul(b,ONE)
    save("H",head)
    save("V",var)
    save("W",shared)
    save("M",b.dot(b))
    out["B_e"] = b.r
    if h:
        defect = b.take(h) - (by_column(z,lam[:h]) - t(z))
        # 2<B y,z> - <z,(lambda - T)z>.
        save("C", z.dot(b.take(h) + defect))
        dual = defect - y.mul(head.take(h),ONE)
        projection = y.T.mul(z)
        out.update(z=z.n,proj=projection.n+projection.r,dual=dual.n+dual.r)
    log("insertions",v,"V W H errors / S",var.r,shared.r,head.r)
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--low",type=int,default=0)
    parser.add_argument("--high",type=int,default=18)
    parser.add_argument("--parity",type=int,choices=(-1,1))
    parser.add_argument("--seconds",type=int,default=21600)
    parser.add_argument("--tag",default="records")
    parser.add_argument("--resume",action="store_true")
    args = parser.parse_args()
    assert 0 <= args.low <= args.high <= 18 and 1 <= args.seconds <= 72000
    assert re.fullmatch(r"[A-Za-z0-9_-]+",args.tag)
    assert all(os.environ.get(k)=="1" for k in (
        "OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    out = HERE / args.tag
    assert out.resolve().parent == HERE
    out.mkdir(exist_ok=True)
    log("pid",os.getpid(),"args",sys.argv,"free",psutil.virtual_memory().available)
    sources = source_fingerprints()
    g = Geometry()
    completed = 0
    for v in g.labels:
        s,e = v
        if not args.low <= s <= args.high or (args.parity and args.parity != e):
            continue
        g.evict(s)
        path = out / f"s{s}e{e}.json"
        if path.exists():
            assert args.resume
            record = json.loads(path.read_bytes())
            assert record["sources"] == sources and record["v"] == list(v)
            assert record["tensor"] == DIGEST and record["d"] == len(g.labels[v])
            assert record["proposal"] == sha256((COLUMNS / f"s{s}e{e}.npz").read_bytes()).hexdigest()
            log("resume",v)
        else:
            assert time.monotonic()-CLOCK < args.seconds
            assert psutil.virtual_memory().available > 12*2**30
            record = measure(g,v,sources)
            data = (json.dumps(record,separators=(",",":"))+"\n").encode()
            with path.open("xb") as stream:
                stream.write(data)
            assert path.read_bytes() == data
            log("saved",v,sha256(data).hexdigest())
        completed += 1
    assert completed > 0
    log("sectors",completed,"output",out)


if __name__ == "__main__":
    main()
