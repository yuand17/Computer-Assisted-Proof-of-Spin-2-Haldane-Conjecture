"""Optional proposal generation for an empty server-side scratch directory.

Ordinary floating-point proposals alone have no certification role.
The only non-round code import is the installed scientific stack.
"""
from argparse import ArgumentParser
from hashlib import sha256
import os
import resource
import time
import numpy as np
import psutil
from scipy.linalg import eigh

from angular import Geometry, ROOT, DIGEST, K, S, contract

if not __debug__:
    raise RuntimeError("Enable assertions")


def dense(ball):
    return ball.a.astype(np.float64) * (2.0**ball.e / S)


def propose(g, v):
    t = np.array(g.T(v).a,dtype=np.float64,order="F")
    t /= S
    if t.shape[0] == 1:
        w,u = np.array([t[0,0]]),np.eye(1)
    else:
        w,u = eigh(t,driver="evd",overwrite_a=True)
    del t
    order = np.argsort(-np.abs(w))
    keep = order[np.abs(w[order]) > 0.36]
    large = np.count_nonzero(abs(w[keep]) > 0.42)
    lam = w[keep]
    x = u[:,keep]
    z = np.empty((len(w),large),np.float64)
    if large:
        a = x[:,:large]
        t2a = a*lam[:large]**2
        c = dense(g.diag[v])
        y = (c+float(K))*t2a + u @ ((w[:,None]**2)*(u.T @ (c*a)))
        for d in g.edge[v]:
            size,rows,cols,mult = g.links[v,d]
            p = dense(mult)[:,None]
            jx = np.zeros((size,large))
            jx[rows] = p*a[cols]
            b = g.T(d).a.astype(np.float64)
            b /= S
            tjx = b @ (b @ jx)
            del b
            y[cols] -= float(contract(v[0],d[0])) * p*tjx[rows]
        # Complementary inverse proposal from the tail eigenvectors.
        proj = u.T @ y
        tail = np.ones(len(w),dtype=bool)
        tail[keep] = False
        proj[keep] = 0
        proj[tail] /= lam[:large]-w[tail,None]
        z = u @ proj
    return dict(sha=DIGEST, X=x, lam=lam, Z=z)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--low",type=int,default=0)
    parser.add_argument("--high",type=int,default=18)
    parser.add_argument("--parity",type=int,choices=(-1,1))
    parser.add_argument("--seconds",type=int,default=7200)
    parser.add_argument("--resume",action="store_true")
    args = parser.parse_args()
    assert 0 <= args.low <= args.high <= 18 and 1 <= args.seconds <= 36000
    assert all(os.environ.get(k)=="1" for k in (
        "OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"))
    scratch = ROOT / "scratch/relay"
    assert scratch.resolve() == scratch
    scratch.mkdir(exist_ok=True,parents=True)
    started = time.monotonic()
    print("Proposals only, pid",os.getpid(),"scratch",scratch,flush=True)
    g = Geometry()
    for v in g.labels:
        s,e = v
        if not args.low <= s <= args.high or (args.parity and args.parity != e):
            continue
        path = scratch / f"s{s}e{e}.npz"
        g.evict(s+1)
        if path.exists():
            assert args.resume
            with np.load(path,allow_pickle=False) as f:
                assert str(f["sha"]) == DIGEST
            print("Existing proposal",v,flush=True)
            continue
        assert time.monotonic()-started < args.seconds
        assert psutil.virtual_memory().available > 12*2**30
        result = propose(g,v)
        with path.open("xb") as stream:
            np.savez(stream,**result)
        print(v,"count",len(result["lam"]),"large",result["Z"].shape[1],
              "seconds",round(time.monotonic()-started,2),
              "peak_KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
              sha256(path.read_bytes()).hexdigest(),flush=True)


if __name__ == "__main__":
    main()
