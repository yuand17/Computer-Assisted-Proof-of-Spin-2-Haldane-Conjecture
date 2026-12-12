"""Optional Linux AVX-512 speedup of the literal signed int64 reference product.

Compile under the server round root (outside the committed source tree):
    g++ -O3 -std=c++17 -fPIC -shared -mavx512f intdot.cpp -o "$R/tmp/intdot.so"
Then run this file with 'test' or 'relay [matrix.py options]'.
The C++ code expects contiguous row-major signed int32 inputs.
"""
from ctypes import CDLL, c_void_p, c_ssize_t
from pathlib import Path
from hashlib import sha256
from time import monotonic
import os
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
FILE = Path(os.environ["TMPDIR"]) / "intdot.so"
assert "avx512f" in Path("/proc/cpuinfo").read_text()
lib = CDLL(str(FILE))
dot = lib.exact_dot
dot.argtypes = [c_void_p]*3 + [c_ssize_t]*3
dot.restype = None


def exact_dot(a, b):
    """Call only after the problem-specific absolute dot-sum proof."""
    m, k = a.shape
    l, n = b.shape
    assert l == k and a.dtype == b.dtype == np.int32
    if not (m and k and n):
        return np.zeros((m,n),np.int64)
    x = np.ascontiguousarray(a)
    y = np.ascontiguousarray(b)
    c = np.empty((m,24*((n+23)//24)),np.int64)
    dot(x.ctypes.data,y.ctypes.data,c.ctypes.data,m,k,n)
    return c[:,:n]


def dot64(a, b):
    assert a.dtype == b.dtype == np.int64
    if a.size:
        assert int(a.max()) < 1<<31 and int(a.min()) >= -(1<<31)
    if b.size:
        assert int(b.max()) < 1<<31 and int(b.min()) >= -(1<<31)
    return exact_dot(np.asarray(a,np.int32),np.asarray(b,np.int32))


def record():
    for f in (HERE/"intdot.py",HERE/"intdot.cpp",FILE):
        print(f.name,sha256(f.read_bytes()).hexdigest())


def test():
    rng = np.random.default_rng(11013)
    for m,k,n,d in ((1,1,1,31),(7,2,25,30),(16,127,24,23),(19,128,48,22),
                    (15,129,49,22),(35,221,113,20),(8,7500,6,21),(9,16623,9,21),
                    (3,0,13,10),(11,175,0,10),(257,13,300,25)):
        assert k*(1<<d)**2 < 2**63
        a = rng.integers(-(1<<d),1<<d,(k,m),dtype=np.int32).T
        b = rng.integers(-(1<<d),1<<d,(n,k),dtype=np.int32).T
        if d==31:
            a[0,0], b[0,0] = -(1<<31), (1<<31)-1
        c = exact_dot(a,b)
        assert c.shape == (m,n) and c.dtype == np.int64
        assert np.array_equal(c,a.astype(object)@b.astype(object))
        assert np.array_equal(c,dot64(a.astype(np.int64),b.astype(np.int64)))
    size = (256,7500,256)
    m,k,n = size
    a = rng.integers(-2**21,2**21,(m,k),dtype=np.int32)
    b = rng.integers(-2**21,2**21,(k,n),dtype=np.int32)
    tic = monotonic()
    c = exact_dot(a,b)
    print("panel", size,"seconds",monotonic()-tic,flush=True)
    assert np.array_equal(c,np.einsum("ik,kj->ij",a,b,dtype=np.int64))
    print("all signed matrix tests passed")


if __name__ == "__main__":
    record()
    mode = sys.argv.pop(1)
    if mode == "test":
        test()
    elif mode == "relay":
        sys.path.insert(0,str(HERE.parent/"workers"/"relay2"))
        import balls
        import matrix
        from test_balls import arithmetic
        balls.exact_dot = exact_dot
        arithmetic()
        matrix.main()
    else:
        raise ValueError(mode)
