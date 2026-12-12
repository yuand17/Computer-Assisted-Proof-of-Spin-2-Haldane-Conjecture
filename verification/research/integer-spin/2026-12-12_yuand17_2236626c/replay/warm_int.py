"""Optional AVX-512 implementation of the signed int64 heat check.

Install the same exact matrix kernel as for the independent D988 test.
The input row tests in warm_compression.py imply the absolute dot bounds.
"""
from contextlib import redirect_stdout
from fractions import Fraction as F
import io
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"workers"/"pressure2"))
import warm_compression as warm
from intdot import dot64,record


def exact_cross(a,b,pure):
    assert pure and a.shape[1]==b.shape[1]<=5000
    return dot64(a,b.T)


def main():
    record()
    warm.cross = exact_cross
    assert len(sys.argv)==1
    sys.argv.append("--pure")
    buf = io.StringIO()
    try:
        with redirect_stdout(buf):
            warm.run()
    finally:
        print(buf.getvalue(),end="")
    m = {}
    for line in buf.getvalue().splitlines():
        if line.startswith("M "):
            _,c,l,h = line.split()
            assert c not in m
            m[c]=F(l),F(h)
    assert set(m)==set("012")
    assert m["0"][1]<=F("2.06297690")
    assert m["1"][0]>=F("2.09653454")
    assert m["2"][1]<=F("2.13083802")
    print("PASS all three one-sided auxiliary trace bounds")


if __name__ == "__main__":
    main()
