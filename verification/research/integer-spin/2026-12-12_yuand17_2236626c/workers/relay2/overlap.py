"""Compare basis-independent D988 trace intervals from two JSON directories.

Run: python -B overlap.py FIRST SECOND [--cone] [--signs]
No column archives, trial tensors, numerical libraries or solver are read.
Only endpoint.py and the two complete sets of s<spin>e<parity>.json are
needed. This comparison is diagnostic, not a substitute for producing
and verifying the matrix observations. No proof interval is intersected.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import re

from endpoint import S, U, TENSORS, MIDDLE, bounds, central, radii

if not __debug__:
    raise RuntimeError("Enable assertions")

DIMS = (14,25,30,27,21,14,8,4,2,1)
LENGTHS = MIDDLE + ((164,6068),)
KINDS = ("norm", "first", "second")


def sectors():
    """Count parity multiplicities independently by unordered spin pairs."""
    out = {}
    for s in range(19):
        for e in (-1,1):
            d = 0
            for i,m in enumerate(DIMS):
                if 2*i >= s:
                    d += m*(m-1)//2
                    if e == (-1)**s:
                        d += m
                d += sum(m*r for j,r in enumerate(DIMS) if i < j and j-i <= s <= i+j)
            if d:
                out[s,e] = d
    assert len(out)==37 and sum((2*s+1)*d for (s,e),d in out.items()) == 988**2
    return out


def unique(pairs):
    obj = dict(pairs)
    assert len(pairs) == len(obj), "duplicate JSON key"
    return obj


def reject(x):
    raise ValueError("expected an integer-only record, got "+x)


class Measurements:
    def __init__(self, path, dimensions):
        self.path = path.resolve()
        names = {f"s{s}e{e}.json" for s,e in dimensions}
        found = {p.name for p in self.path.iterdir() if re.fullmatch(r"s\d+e-?\d+\.json",p.name)}
        assert found == names, (path,"missing",names-found,"unexpected",found-names)
        self.digest = sha256()
        self.sources = None
        self.retained = 0
        self.mixed = 0
        self.sourced = 0

    def read(self, s, e, d):
        name = f"s{s}e{e}.json"
        blob = (self.path/name).read_bytes()
        self.digest.update(name.encode("ascii")+b"\x00"+sha256(blob).digest())
        a = json.loads(blob,object_pairs_hook=unique,parse_float=reject,parse_constant=reject)
        assert a["v"] == [s,e] and a["d"] == d
        assert all(type(a[k]) is int for k in ("d","h","r","tt","res","gram"))
        assert a["tt"] > 0
        if "sources" in a:
            assert a["tensor"] == TENSORS["b988"]
            assert re.fullmatch("[0-9a-f]{64}",a["proposal"])
            assert set(a["sources"]) == {"balls.py","matrix.py","angular.py","magnetic.py"}
            assert all(re.fullmatch("[0-9a-f]{64}",h) for h in a["sources"].values())
            if self.sources is None:
                self.sources = a["sources"]
            assert a["sources"] == self.sources, (s,e,"mixed versions of source code")
            self.sourced += 1
        self.retained += a["r"]
        self.mixed += a["h"]
        return a

    def summary(self):
        assert self.sourced in (0,37)
        return dict(digest=self.digest.hexdigest(), retained_columns=self.retained,
                    dual_columns=self.mixed, source_hashes=self.sources)


def scaled(record, data, n, denominator, norms):
    """The integers below share the exact denominator S**n."""
    center = central(record,n)
    radius = radii(record,n,data,*norms)
    assert denominator % U == 0
    result = []
    for x,r in zip(center,radius,strict=True):
        assert type(x) is int and r >= 0
        y = r*denominator
        assert y.denominator == 1
        result.append((x,y.numerator))
    assert len(result)==3
    return result


def compare(first, second, label, worst):
    for kind,(x,r),(y,t) in zip(KINDS,first,second,strict=True):
        gap, budget = abs(x-y), r+t
        if gap > budget:
            raise AssertionError((label,kind,"disjoint intervals",
                                  (gap*10**12)//max(1,budget),"in units of 1e-12"))
        old,den,_ = worst[kind]
        if gap*den > old*budget:
            worst[kind] = (gap,budget,label)


def worst_report(worst):
    return {key:dict(separation_fraction_ceil_in_1e_12=-((-a*10**12)//b),
                     label=label) for key,(a,b,label) in worst.items()}


def strict_signs(sums):
    """Two endpoint signs per size from each data set, never their intersection."""
    density = Q("-0.0834")/38
    worst = None
    for n,h in LENGTHS:
        incoming, outgoing = n*density, Q(-h,10**6)
        assert incoming < outgoing and sums[n][0][0] > sums[n][0][1]
        for side, y in (("incoming",incoming),("outgoing",outgoing)):
            g = Q(2,n)
            coeff = (y*(y+g),-2*y-g,1)
            top = sum(c*x+abs(c)*r for c,(x,r) in zip(coeff,sums[n],strict=True))
            value = top / (S**n)
            upper = -((-value*10**12)//1)
            assert value < 0, (n,side,upper)
            if worst is None or value > worst[0]:
                worst = (value, n, side, upper)
        density = outgoing/n
    assert density == Q("-.000037")
    return dict(worst_n=worst[1],side=worst[2],worst_upper_in_1e_12=worst[3],
                density_strictly_above=str(density))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("first",type=Path)
    parser.add_argument("second",type=Path)
    parser.add_argument("--cone",action="store_true",help="use separately proved stronger norms")
    parser.add_argument("--signs",action="store_true",help="also require all 42 medium-size signs in each run")
    args = parser.parse_args()
    norms = (Q("1.041"),Q("4.201"),Q("8.495")) if args.cone else (9,81,162)
    dims = sectors()
    sets = [Measurements(path,dims) for path in (args.first,args.second)]
    assert sets[0].path != sets[1].path
    assert len(LENGTHS) == 21 and len(dict(LENGTHS)) == len(LENGTHS)
    sums = [{n:[[0,0] for _ in KINDS] for n,_ in LENGTHS} for _ in sets]
    worst = {key:(0,1,None) for key in KINDS}
    empty = compared = 0
    for (s,e),d in dims.items():
        data = [a.read(s,e,d) for a in sets]
        if data[0]["r"] == data[1]["r"] == 0:
            empty += 1
        base = [bounds(v,*norms) for v in data]
        for n,_ in LENGTHS:
            term = [scaled(v,b,n,S**n,norms) for v,b in zip(data,base)]
            compare(term[0],term[1],[s,e,n],worst)
            compared += 3
            for i,contribution in enumerate(term):
                for k,(x,r) in enumerate(contribution):
                    sums[i][n][k][0] += (2*s+1)*x
                    sums[i][n][k][1] += (2*s+1)*r
    assert compared == 2331
    totals = {key:(0,1,None) for key in KINDS}
    for n,_ in LENGTHS:
        compare(sums[0][n],sums[1][n],[n],totals)
    report = dict(block_comparisons=compared,total_comparisons=3*len(LENGTHS),
                  blocks_with_no_columns_in_either=empty,norm_caps=list(map(str,norms)),
                  inputs=[s.summary() for s in sets],
                  worst_blocks=worst_report(worst),worst_totals=worst_report(totals))
    assert report["inputs"][0]["digest"] != report["inputs"][1]["digest"], "same raw input twice"
    if args.signs:
        report["independent_signs"] = [strict_signs(s) for s in sums]
    report["all_intervals_overlap"] = True
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
