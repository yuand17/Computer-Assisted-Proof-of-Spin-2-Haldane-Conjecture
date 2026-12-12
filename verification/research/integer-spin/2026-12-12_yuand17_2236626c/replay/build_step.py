"""Fresh integer matrix jobs. Called in the clean copy made by rebuild.py."""
from pathlib import Path
from fractions import Fraction as F
import json
import os
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parents[1]
SUPPORT = ROOT/"workers"
FAST = os.environ["USE_SIGNED_SIMD"]=="1"
assert ROOT == Path.cwd()
mode = sys.argv.pop(1)


def exact_long():
    os.environ["ENERGY_PURE"]="1"
    sys.path.insert(0,str(SUPPORT/"energy"))
    import magnetic
    assert magnetic.PURE
    if FAST:
        import strict
        strict.intdot.record()
        strict.magnetic = magnetic
        magnetic.mm = strict.mm
        import wide6
        assert wide6.PURE and wide6.mm is strict.mm
        wide6.add_digits = lambda y,a,b: strict.add_digits(y,a,b,5,7,1<<20)
    if mode=="ordinary":
        import integer_blocks
        if FAST:
            integer_blocks.asdot = strict.asdot
        integer_blocks.main()
    else:
        import measure4b
        measure4b.run()


def angular():
    sys.path.insert(0,str(SUPPORT/"energy"))
    import index_checks as c
    inp = c.DATA.read_bytes()
    assert c.sha256(inp).hexdigest()==c.SHA
    c.check(*c.reduced_tensor(json.loads(inp)))


def auxiliary():
    sys.path.insert(0,str(SUPPORT/"pressure2"))
    if FAST:
        import warm_int
        warm_int.main()
    else:
        import warm_compression as wc
        sys.argv.append("--pure")
        wc.run()


def seams():
    # Limit this task to the 57 blocks at n=8 and their angle sum.
    sys.path.insert(0,str(SUPPORT/"pressure2"))
    sys.argv.append("--physical")
    import one_width
    one_width.seam()


def long_signs():
    from long_signs import run
    a,b,_,slope=run(SUPPORT/"energy",F("-.000037"))
    assert a==F("-.00132") and b==F("-.000261") and slope<0


def propagate():
    sys.path.insert(0,str(SUPPORT/"powers2"))
    import plain
    assert plain.ROWS==((392,966,1210,452),(208,1528,2184,838),(0,2596,4114,1632))
    assert plain.proof(312,261,96,448,plain.ROWS,warm=F("67.3"),x224=F(".00132"))<=6890


if mode in ("ordinary","response"):
    exact_long()
elif mode=="ladders":
    angular()
elif mode=="boundary":
    auxiliary()
elif mode=="physical":
    seams()
elif mode=="signs":
    long_signs()
elif mode=="propagate":
    propagate()
else:
    raise ValueError(mode)
