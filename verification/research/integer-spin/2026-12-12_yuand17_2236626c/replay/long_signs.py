"""Integer/rational scalar check with direct endpoint tests at 224, 312 and 336.

Inputs: recorded D1573 measurement enclosures plus four frozen proposals and
the original tensor. No primary jet, assembled moments or fitted energies.
Use --data workers/energy in a fresh server reproduction. Default is the
separate committed primary result tree. See the matrix proofs for how to
regenerate the necessary inputs.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse
from math import comb
import sys
if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"workers/long2"))
import recheck as r

TRIAL = ROOT.parent/"2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json"
DATA = ROOT/"results/primary/workers/energy"
OBS = "4e39605876e75f7117c53245b13f6c9f02c7f2b801aafdbb66c8bfa46991bdef"
RES = "12cec7e219b42373790bf4992c46c31e87751503c7e92af072362985bc82a8fd"
SHIFT = F("4.76124821542906")
OLD = F("4.76124819623059")
assert SHIFT == r.SHIFT and OLD == r.KAPPA


def test(n, values, lower, target, t, units):
    """Bound raw polynomial coefficients without trial normalization."""
    assert target > lower and values[0].lo > 0 and len(values) == (5 if t else 3)
    for i,x in enumerate(values):
        print("moment",n,i,*x.shown())
    for y,margin in zip((lower,target),units,strict=True):
        a = n*(SHIFT-OLD)-y
        p = [a*(a-F(2,n)), 2*a-F(2,n), F(1)]
        # Coefficients of (X+a)(X+a-2/n) times the squared filter.
        coeff = [sum(p[i]*comb(2,j)*(-t)**j for i in range(3)
                     for j in range(3) if i+j==k) for k in range(len(values))]
        upper = sum(c*(x.hi if c>0 else x.lo) for c,x in zip(coeff,values,strict=True))
        assert upper < -F(margin,10**12) < 0, (n,y,upper)
        print("n",n,"target",y,"upper in 1e-12 units <=", -((-upper*10**12)//1))
    return target/n


def run(path=DATA, incoming=F("-.000037")):
    assert incoming >= F("-.000037")
    # We intentionally weaken the input at the first step.
    blocks,ob = r.read(path/"integer_blocks.json",OBS if path==DATA else None)
    data,rs = r.read(path/"integer4.json",RES if path==DATA else None)
    print("measurement files",ob,rs)
    roots,initial,f,arcs = r.prep(r.ENERGY,TRIAL,blocks,False,r.parseval)
    assert len(roots)==38 and set(data)==set(roots) and len(arcs)==8
    assert sum(v["signed"] for v in data.values())==13
    jets = {}
    for name in sorted(data):
        assert data[name]["complete"] is True
        jets[name] = r.root(data[name],roots[name],initial[name])
        assert len(jets[name])==5
    lead = "0:1:0"
    z = jets[lead]
    assert z[0].lo > F(".999")
    assert max(abs(a[0]) for name,a in jets.items() if name!=lead) < F(".999")
    assert all(radius < F(".999") for _,radius,_ in arcs)
    slope = z[1]/z[0] + (SHIFT-OLD)
    assert slope.hi < -F(1,10**14)
    print("limiting shifted slope",*slope.shown())
    def raw(n):
        return r.totals(jets,n,2 if n==224 else 4,f,arcs)[0]
    a = test(224,raw(224),224*F("-.000037"),F("-.00132"),F(0),(3400000,19000))
    b = test(312,raw(312),312*a,F("-.000261"),F(".0612"),(7000000,1400))
    c = test(336,raw(336),336*a,F("-.000255"),F(".0612"),(6500000,4000))
    print("PASS 6 signs. Requires the measured enclosures, incoming density, 2/n and density monotonicity.")
    return 224*a,312*b,336*c,slope.hi


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--data",type=Path,default=DATA)
    run(arg.parse_args().data.resolve())
