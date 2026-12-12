"""Deterministic arithmetic tests. Optional comparison of two D988 replays
that use identical input columns. No writes. Assertions must be enabled.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import numpy as np

import balls
from balls import Ball, S, kernel, norm

if not __debug__:
    raise RuntimeError("Enable assertions")


def raw(x):
    return x.a.astype(object) * (1<<x.e)


def length2(x):
    return sum(int(t)**2 for t in x.flat)


def arithmetic():
    rng = np.random.default_rng(203723)
    for d, n in ((1,1),(2,3),(175,19),(7499,4),(7500,5)):
        x = rng.integers(-S, S, (d,n), dtype=np.int64)
        y = rng.integers(-S, S, (d,n), dtype=np.int64)
        x[:,0], y[:,0] = S,-S
        if n>1:
            x[:,1], y[:,1] = S//2+3, S
        v, w = x.astype(object), y.astype(object)
        assert norm(x)**2 >= length2(v) and norm(y)**2 >= length2(w)
        for mode,a,b,u in (("mat", x.T,y,v.T@w), ("diag",x,y,(v*w).sum(axis=0)),
                           ("scale",x,y[:,:1],v*w[:,:1])):
            z,e = kernel(a,b,mode)
            assert np.array_equal(z, u//(S<<e))
        p,r = Ball(x),Ball(y)
        rows = np.arange(d-1,-1,-1)
        z = p.scatter(d,rows,np.arange(d),Ball(y[:,-1]))
        assert length2((v*w[:,-1:])[::-1] - raw(z)*S) <= (z.r*S)**2
        t = p.T.mul(r)
        assert length2(v.T@w - raw(t)*S) <= (t.r*S)**2
        g = p.dot(r)
        assert length2((v*w).sum(axis=0) - raw(g)*S) <= (g.r*S)**2
        u = p.scale(684) - r.scale(-93)
        assert length2(684*v + 93*w - raw(u)) <= u.r**2
        z = t - t.T
        assert length2(v.T@w-w.T@v - raw(z)*S) <= (z.r*S)**2
    # A Cholesky panel shape including larger integer factors.
    a = rng.integers(-(1<<25),1<<25,(8,7500),dtype=np.int32)
    b = rng.integers(-(1<<25),1<<25,(7500,6),dtype=np.int32)
    # Scale to the actual witness row-sum regime.
    a >>= 6
    b >>= 6
    assert np.array_equal(balls.exact_dot(a,b), a.astype(object)@b.astype(object))
    print("Five-point exact kernel, signed floors, norm and ball tests passed.")


def compare(path,reference):
    matches = 0
    for f in sorted(path.glob("s*e*.json")):
        a,b = (json.loads(t.read_bytes()) for t in (f,reference/f.name))
        for key in ("v","r","h","d","lambda"):
            assert a.get(key) == b.get(key), (f.name,key)
        for key in ("V","W","M","H","C"):
            if key in a or key in b:
                x,y = np.array(a[key],object),np.array(b[key],object)
                assert x.shape == y.shape
                assert length2(x-y) <= (a[key+"_e"]+b[key+"_e"])**2, (f.name,key)
        matches += 1
    assert matches
    print("Shared-column Frobenius comparisons passed for",matches,"sectors.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compare",nargs=2,type=Path)
    args = parser.parse_args()
    arithmetic()
    if args.compare:
        compare(*args.compare)
