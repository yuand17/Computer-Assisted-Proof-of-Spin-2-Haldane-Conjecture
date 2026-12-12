"""Replay stored D1573 records with checked-width signed integer dot products.

Set TMPDIR to the private build directory described in intdot.py. Run with
    python -B replay/strict.py ordinary 0 ... --seconds 7200
    python -B replay/strict.py response 0:1:0 ... --seconds 7200
    python -B replay/strict.py verify 0:1:0 ...
Use only on a replay copy with all proposals in place. The original pure
NumPy implementation remains available without this optional acceleration.
"""
import os
import sys
import json
import hashlib
from pathlib import Path
import numpy as np
import intdot

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]
os.environ["ENERGY_PURE"] = os.environ["REVIEW_PURE"] = "1"


def narrow(x, bound):
    assert x.dtype in (np.int32, np.int64)
    assert int(x.min(initial=0)) >= -bound and int(x.max(initial=0)) <= bound
    return np.ascontiguousarray(x, dtype=np.int32)


def add_digits(out, a, b, width, bands, cap):
    assert a.ndim == b.ndim == 3 and a.shape[0] == b.shape[0] == width
    assert out.shape == (bands, a.shape[1], b.shape[2]) and out.dtype == np.int64
    assert a.shape[2] == b.shape[1] and a.shape[2]*width*cap**2 < 2**63
    x, y = narrow(a,cap), narrow(b,cap)
    for i in range(width):
        for j in range(min(width,bands-i)):
            out[i+j] += intdot.exact_dot(x[i],y[j])


def mm(a,b):
    assert a.shape[2] <= 221
    c = np.zeros((7,a.shape[1],b.shape[2]),np.int64)
    add_digits(c,a,b,5,7,1<<20)
    return magnetic.carry(c)


def raw(a,b):
    assert a.shape[2] <= 221
    c = np.zeros((5,a.shape[1],b.shape[2]),np.int64)
    add_digits(c,a,b,4,5,(1<<21)+513)
    return c


class Matrix(np.ndarray):
    # Identical integer product for the deflation and the two Gram factors.
    # Their row tests precede every use and bound absolute sums by 2**52.
    def __matmul__(self, other):
        return intdot.exact_dot(self, other)


def asdot(a):
    return narrow(a,1<<26).view(Matrix)


def main():
    global magnetic
    intdot.record()
    print("strict.py",hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    mode = sys.argv.pop(1)
    if mode == "verify":
        sys.path.insert(0,str(ROOT/"workers"/"review"))
        import four_arith
        assert four_arith.PURE
        four_arith.raw = raw
        import four_trial
        sys.argv.append("--verify")
        four_trial.main()
        return
    sys.path.insert(0,str(ROOT/"workers"/"energy"))
    import magnetic
    assert magnetic.PURE and magnetic.DI is np.int64
    magnetic.mm = mm
    import wide6
    assert wide6.mm is mm and wide6.PURE
    wide6.add_digits = lambda out,a,b: add_digits(out,a,b,5,7,1<<20)
    sys.argv.extend(["--compare","--require-frozen"])
    if mode == "ordinary":
        import integer_blocks as blocks
        assert blocks.BLAS is np.int64
        blocks.asdot = asdot
        original_run = blocks.run
        reference = json.loads((blocks.HERE/"integer_blocks.json").read_bytes())["blocks"]

        def checked_run(t,mag,vals,s,e,write):
            assert not write
            ans = original_run(t,mag,vals,s,e,write)
            before = reference[f"{s}:{e}"]
            for key in ("J","parity","n","k","transfer_fn","head","gram_res","q"):
                assert blocks.clean(ans.get(key))==before.get(key), (s,e,key)
            return ans
        blocks.run = checked_run
        blocks.main()
    elif mode == "response":
        import measure4b
        measure4b.run()
    else:
        raise ValueError(mode)
    print("strict integer comparison passed", mode)


if __name__ == "__main__":
    main()
