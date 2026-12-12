"""Independent scalar replay of D1573 integer measurements, Python 3.11+.

No imports from the producer. The measurement transcripts are hypotheses.
Rebuild every contour, close responses with the true spectral projector,
bound the internal traces and check both physical endpoints on both rings.
Only stdout is written. --pilot checks structure and any available records,
and is never an acceptance mode. Run with assertions and bytecode disabled.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import ceil, comb, factorial, isqrt, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

HERE = Path(__file__).resolve().parent
ENERGY = HERE.parent / "energy"
HASHES = {
    "sha": "e432b20167c44f83d088d93ac1e130a4b10c662466cfe6de411f443cfd873be4",
    "gauge": "0627a419935588d887bd87e810b67f45f3957be07f0fd4926d852152a2454426",
    "legs": "fd3911258c368e761263cfd929bdee9ee79d534495321c91e4ced1749e307945",
    "heads": "1ebe3d4fc99581722471bc61e6b099925a05356225989db89c69806074039dd8",
    "low": "a1425e5ab77fdac1c8e69ec7648b151fb6295c2e5305f8b59ce77ce91fc7970d",
    "tables": "c83c73a8b8c3b894e06caa7e6f881cd7006f2c3df2408624d387cd27af6e71b2",
}
KAPPA = F(476124819623059, 10**14)
SHIFT = F(476124821542906, 10**14)
T = F("1.011")
TABLE = F("1e-23")
GRID = 1 << 212
Q, EPS, CROSS, RHO = map(F, (".845", "1.03e-8", ".0093", "1.052"))
RADII = {"0:-1": 85596, "0:1": 85064, "1:-1": 84992, "1:1": 85137,
         "2:-1": 85850, "2:1": 84961, "3:-1": 85449, "3:1": 85750}

# Number of words hitting l specified bonds at positive order k.
C = {}
for k in range(1, 5):
    for l in range(1, k + 1):
        words = sum(len(set(seq)) == l for seq in product(range(l), repeat=k))
        C[l, k] = (F("1.041") if k == 1 else
                   F("4.201") * T**(l-1) * 9**(k-2) * words / factorial(k))


def down(x):
    return F((F(x) * GRID) // 1, GRID)


def up(x):
    return -down(-x)


def sqrtlo(x):
    f = F(x)
    return F(isqrt((f.numerator * GRID**2) // f.denominator), GRID)


def sqrthi(x):
    return sqrtlo(x) + F(1, GRID)


def display(x, direction=1, digits=23):
    n = -direction * ((-direction * F(x) * 10**digits) // 1)
    a, b = divmod(abs(n), 10**digits)
    return ("-" if n < 0 else "") + f"{a}.{b:0{digits}d}"


class Box:
    """Outward dyadic endpoints. Scalar inputs are treated as exact."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = down(lo)
        self.hi = up(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        b = asbox(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + -asbox(other)

    def __mul__(self, other):
        b = asbox(other)
        p = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = asbox(other)
        assert b.lo * b.hi > 0
        return self * Box(1 / b.hi, 1 / b.lo)

    def __pow__(self, n):
        # Only nonzero intervals are raised to a power.
        assert self.lo * self.hi > 0 and type(n) is int
        a, b = self.lo**n, self.hi**n
        return Box(min(a, b), max(a, b))

    def __abs__(self):
        return max(abs(self.lo), abs(self.hi))

    def shown(self):
        return display(self.lo, -1), display(self.hi)


def asbox(x):
    return x if isinstance(x, Box) else Box(x)


def spread(x, e):
    assert e >= 0
    return Box(x - e, x + e)


def overlaps(x, raw):
    c, e = map(F, raw)
    assert e >= 0 and max(c - e, x.lo) <= min(c + e, x.hi)


def powers(z, n):
    """Formal series b=z^n from z b' = n z' b, n can be negative."""
    b = [z[0]**n]
    for h in range(1, len(z)):
        b.append(sum(((n + 1) * i - h) * z[i] * b[h-i]
                     for i in range(1, h+1)) / (h * z[0]))
    return b


def read(path, expected=None):
    def nodup(pairs):
        row = dict(pairs)
        assert len(row) == len(pairs)
        return row
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    if expected:
        assert digest == expected, path.name
    return json.loads(raw, object_pairs_hook=nodup, parse_float=F), digest


def frob_gram(block, vals):
    n, k = block["n"], len(vals)
    if not n:
        assert not k
        return F(0), F(0)
    f, e = F(block["transfer_fn"]), F(block["gram_res"])
    assert 0 < f < 25 and 0 <= e
    v = 0
    if k:
        h = block["head"]
        defect = F(h["gram"])
        v = F(h["vf"])
        assert 0 <= defect < F(".05") and 0 < v < 6
        assert 0 <= F(h["right"]) < F("1e-8") and 0 <= F(h["left"]) < F(".009")
        assert RHO**2 * (1-defect) > 1+defect
        assert EPS**2 * (1-defect) > F(h["right"])**2
        assert CROSS**2 * (1-defect) > F(h["left"])**2
    offset = F(ceil(F(".844")**2 * 2**52), 2**52)
    delta = n * (F(1, 2**27) + F(120, 2**48)) + sqrthi(F(n*k, 2**52)) * v
    q = delta + sqrthi(offset + e)
    assert q < Q and q <= F(block["q"])
    return f * f, q


def majorant(r, distances):
    """Return op-norm and trace-norm majorants on a circle segment.

    A Schur complement works with every leakage parameter from 0 to 1.
    Use the larger eigenvalue of the two-by-two Gram matrix directly.
    """
    v = 1 / (r - Q)
    d = min(distances)
    gap = d - RHO * EPS * (1 + CROSS * v)
    assert v > 0 and gap > 0
    h = RHO / gap
    a, b, c, f = h, h*CROSS*v, h*EPS*v, v + h*CROSS*EPS*v*v
    tr = a*a + b*b + c*c + f*f
    det = (a*f - b*c)**2
    op = sqrthi((tr + sqrthi(tr*tr - 4*det)) / 2)
    nu = sqrthi((1 + (CROSS*v)**2) * (1 + (EPS*v)**2))
    trace = up(nu * d * h * sum(1/x for x in distances))
    return op, trace


def partition(vals, r):
    # The entire corrected-to-actual homotopy stays separated.
    majorant(r, [abs(abs(a)-r) for a in vals])
    for i, a in enumerate(vals):
        if abs(a) < r:
            continue
        s = F(7, 16) * min([abs(a)-Q] + [abs(a-b) for b in vals if b != a])
        assert s > 0 and abs(a) - s > Q and vals.count(a) == 1
        assert all(abs(a-b) > 2*s for b in vals if a != b)
        distances = [s if b == a else abs(a-b)-s for b in vals]
        m, _ = majorant(abs(a)-s, distances)
        yield i, (a, s, m)


def integrals(vals, r, count=144):
    """Upper Darboux sums, uniform in normalized quarter-angle u."""
    sums = [F(0)] * 5
    v = 1 / (r-Q)
    for i in range(count):
        u, end = F(i, count)**2, F(i+1, count)**2
        # 2(1-cos(pi u/2)) >= both of these quantities, 0 <= u <= 1.
        w = (F(3, 2)*u)**2
        chord = max(2*u*u, w-w*w/12)
        for sign in (-1, 1):
            ds = [sqrtlo((abs(a)-r)**2 + r*abs(a)*(chord if sign*a > 0 else 2))
                  for a in vals]
            norm, trace = majorant(r, ds)
            z = up((end-u) * trace / 2)
            sums[0] += z
            for j in range(1, 5):
                sums[j] += up(z * sum(v**h * norm**(j-1-h) for h in range(j)))
    return sums


def parseval(vals, r):
    """Closed angle estimates from the L2 norms of scalar resolvent powers."""
    v = 1 / (r-Q)
    d = min(abs(abs(x)-r) for x in vals)
    denom = d - RHO*EPS*(1+CROSS*v)
    assert d > 0 and denom > 0
    sigma = up(RHO * d * sqrthi((1+(CROSS*v)**2)*(1+(EPS*v)**2)) / denom)
    a, b, c = [], [], []
    for x in vals:
        u, t = r*r, x*x
        gap = abs(u-t)
        a.append(1/gap)
        b.append((u+t) / gap**3)
        c.append((u*u+4*u*t+t*t) / gap**5)
    mass = sigma * sum(map(sqrthi, a))
    norms = [F(1), sqrthi(sum(a)), sqrthi(sum(b)), sqrthi(sum(c))]
    return [up(mass)] + [
        up(mass * sum(comb(j,h+1)*v**(j-1-h)*sigma**h*norms[h] for h in range(j)))
        for j in range(1,5)]


def prep(energy, trial, blocks, pilot, angle):
    sample = read(trial, HASHES["sha"])[0]
    mult = Counter(sample["virtual_spins"])
    assert set(mult) == set(range(11)) and sum((2*j+1)*d for j,d in mult.items()) == 1573
    for key, name in [("gauge", "gauge"), ("tables", "tables4")]:
        read(energy / ("frozen_" + name + ".json"), HASHES[key])
    frozen = read(energy / "frozen_heads.json", HASHES["heads"])[0]
    low = read(energy / "frozen_low.json", HASHES["low"])[0]
    assert frozen["sha"] == HASHES["sha"]
    assert not set(low) & set(frozen["nominal"])
    nominal = {**low, **frozen["nominal"]}
    centers = {t:list(map(F, a)) for t,a in frozen["centers"].items()}
    assert set(centers) == {f"{s}:{h}" for s in range(21) for h in [-1,1]}
    assert {t for t,a in centers.items() if a} == set(RADII)
    for key in ("sha", "gauge", "legs", "heads"):
        assert blocks[key] == HASHES[key]
    data = blocks["blocks"]
    assert set(data) <= set(centers)
    if not pilot:
        assert set(data) == set(centers)
    roots, arcs = {}, []
    dimension, f, q, ncenters = 0, F(0), F(0), 0
    for key, vals in centers.items():
        s, h = map(int, key.split(":"))
        # Count unordered pairs and fixed points without a parity formula.
        n = 0
        for j, d in mult.items():
            if s <= 2*j:
                n += comb(d, 2) + (d if h == (-1)**s else 0)
            for l, u in mult.items():
                if l > j and abs(j-l) <= s <= j+l:
                    n += d*u
        dimension += (2*s+1)*n
        ncenters += len(vals)
        assert 0 <= n <= 17000 and len(vals) <= min(16, n)
        if key in data:
            b = data[key]
            assert (b["n"], b["k"], b["J"], b["parity"]) == (n, len(vals), s, h)
            f2, comp = frob_gram(b, vals)
            q = max(q, comp)
            f += (2*s+1) * f2
        if vals:
            r = F(RADII[key], 10**5)
            assert Q < r < F(".99")
            for i, circ in partition(vals, r):
                name = f"{key}:{i}"
                assert F(frozen["locations"][name]["center"]) == vals[i]
                roots[name] = circ
            arcs.append((2*s+1, r, angle(vals, r)))
    assert dimension == 1573**2 and ncenters == 50
    assert len(roots) == 38 and set(roots) == set(nominal) == set(frozen["locations"])
    print("dense blocks", len(data), "virtual dimension", dimension, "largest q", display(q))
    print("weighted transfer squared Frobenius upper from supplied blocks", display(f))
    return roots, nominal, f, arcs


def compose(n):
    if not n:
        yield ()
    for j in range(1, n+1):
        for rest in compose(n-j):
            yield (j,) + rest


def inner_error(n, degree, f, arcs):
    # Direct enumeration of ordered insertion runs.
    res = [f * Q**(n-2) + sum(w*r**(n+1)*z[0] for w,r,z in arcs)] + [F(0)]*degree
    for k in range(1, degree+1):
        for orders in compose(k):
            j = len(orders)
            for widths in product(*(range(1, t+1) for t in orders)):
                ell = sum(widths)
                u = n-j-ell
                assert u >= 2
                mass = prod(C[l,t] for l,t in zip(widths,orders))
                pure = comb(u+j-1, j-1) * Q**(u-2) * f
                lowrank = sum(w * r**(n-ell) * z[j] for w,r,z in arcs)
                res[k] += factorial(k) * F(n, j) * mass * (pure + lowrank)
    return list(map(up, res))


def verify_base(item, is_signed):
    assert all(item[k] == y for k,y in HASHES.items())
    assert item["signed"] is is_signed
    v = item["values"]
    assert len(item["coordinates"]) == 64
    base, extra = set(), set()
    for i,j in product(range(3), repeat=2):
        head = f"{i}{j}:"
        base.update((head+"T", head+"I"))
        for l,k in C:
            key = head+str(l)+str(k)
            if min(i,j) + k <= 2:
                base.add(key)
            elif is_signed and i+j+k <= 4:
                extra.add(key)
    assert base <= set(v["pairs"]) <= base | extra
    if item["complete"]:
        assert set(v["pairs"]) == base | extra
    raw = {**v, "pairs":{k:v["pairs"][k] for k in base}}
    assert sha256(json.dumps(raw, sort_keys=True).encode()).hexdigest() == item["base"]
    return v


def project(circ, a, pairs, left, right):
    center, s, m = circ
    h = abs(center-a)
    d = pairs["00:I"]
    assert h < s and d.lo > F(".95")
    x, rx = right[0][0], right[1][0]
    y, ry = left[0][0], left[1][0]
    assert 0 < x < F("1.01") and 0 < y < F("1.01")
    dx, dy = (up(u*s*m/(s-h)) for u in (rx,ry))
    ds = d + spread(0, dx*dy)
    assert ds.lo > F(".94") and min(d.lo/y-dx, d.lo/x-dy) > 0
    # Orthogonality is unnecessary. y^t Pi (T-a)x is the scalar defect
    # minus the pairing of the complementary left part with the residual.
    t = abs(pairs["00:T"] - a*d) + min(dy*rx, dx*ry)
    delta = up(min(t/ds.lo, s*m*rx/(d.lo/y-dx), s*m*ry/(d.lo/x-dy)))
    assert h + delta < s
    # At zero (D+Pi)^(-1) equals Pi minus the reduced resolvent.
    k0 = up(s*m*(1 + 1/(s-h-delta)))
    return spread(a, delta), ds, k0


def close_order(known, m, nom, left, right, pairs, ds, k0):
    # Evaluate at the nominal coefficient, so neither residual sees a
    # large provisional correction through order two.
    pivot = nom[m] if m <= 2 else F(0)
    z = known + [Box(pivot)]
    inv = {l:powers(z, -l) for l in range(1, m+1)}
    hats = {l:powers(nom, -l) for l in (1, 2)}
    # D_h operator norm majorants, then the change of measured D_h
    # relative to its nominal frozen calculation.
    ops, change = [], []
    for h in range(m+1):
        u = abs(z[h]) + (T if h == 0 else 0)
        if h <= 2:
            shift = abs(z[h] - nom[h])
        for (l,k), c in C.items():
            if k > h:
                continue
            w = inv[l][h-k]
            u += c*abs(w)
            if h <= 2:
                b = hats[l][h-k]
                shift += c*abs(w-b) + TABLE*abs(b)
        ops.append(up(u))
        if h <= 2:
            change.append(up(shift))

    def defect(data, h):
        norms, measured = data
        if h <= 2:
            return up(measured[h] + sum(norms[t]*change[h-t] for t in range(h+1)))
        return up(sum(norms[t]*ops[h-t] for t in range(3)))

    q = [defect(left, h) for h in range(m+1)]
    r = [defect(right, h) for h in range(m+1)]
    # Coefficients of the inverse by an explicit geometric series.
    k_bound = [up(sum(k0**(len(term)+1) * prod(ops[t] for t in term)
                      for term in compose(h))) for h in range(m+1)]
    error = up(sum(q[i] * r[j] * k_bound[m-i-j] for i in range(m+1)
                   for j in range(m-i+1)))

    # Keep measured signs on the 25 smaller roots wherever available.
    total = Box(0)
    for i,j in product(range(3), repeat=2):
        h = m-i-j
        if h < 0:
            continue
        key = f"{i}{j}:"
        total -= z[h] * pairs[key+"I"]
        if h == 0:
            total += pairs[key+"T"]
        for (l,k), c in C.items():
            if k <= h:
                tag = key+str(l)+str(k)
                term = (pairs[tag] if tag in pairs else
                        spread(0, c*left[0][i]*right[0][j]))
                total += term * inv[l][h-k]
    # Exact projection identity, so only the actual projected pairing
    # appears in the denominator. No fixed-point iteration is needed.
    return pivot + (total + spread(0, error)) / ds


def root(item, circ, prior):
    v = verify_base(item, abs(circ[0]) > F(".915"))
    a = list(map(F, v["a"]))
    assert len(a) == 3 and a[1:] == [F(t[0]) for t in prior[1:3]]

    def side(tag):
        norms, res = (list(map(F, v[tag][k])) for k in ("norms", "res"))
        assert len(norms) == len(res) == 3 and min(norms+res) >= 0
        return norms, res

    left, right = side("left"), side("right")
    pairs = {}
    for key,(x,e) in v["pairs"].items():
        i, j = map(int, key[:2])
        err = F(e)
        assert err >= 0
        if key[-1] not in ("I","T"):
            err += TABLE * left[0][i] * right[0][j]
        pairs[key] = spread(F(x), err)
    start, ds, k0 = project(circ, a[0], pairs, left, right)
    result = [start]
    for m in range(1, 5 if item["complete"] else 3):
        result.append(close_order(result, m, a, left, right, pairs, ds, k0))
    return result


def totals(jets, n, degree, f, arcs):
    tail = inner_error(n, degree, f, arcs)
    moments = [spread(0, e) for e in tail]
    for name, coeff in jets.items():
        multiplicity = 2*int(name.split(":")[0])+1
        for k, x in enumerate(powers(coeff[:degree+1], n)):
            moments[k] += multiplicity * factorial(k) * x
    return moments, tail


# Rounded outward caps. None denotes the unused side.
CAPS = {
    224: (("1.01", None), ("-.0006", "-.00059"), (None, ".0000069")),
    336: (("1.001", None), ("-.0000555", None), (None, ".000008733"),
          (".000123263", None), (None, ".002023")),
}


def signs(n, m, incoming, outgoing, t):
    caps = CAPS[n]
    assert len(m) == len(caps)
    for i, (x, (l, h)) in enumerate(zip(m, caps)):
        if l is not None:
            assert x.lo >= F(l), (n, i, "lower", x.shown())
        if h is not None:
            assert x.hi <= F(h), (n, i, "upper", x.shown())

    def value(y, rounded=False):
        def linear(a, b):
            u = [F(0)] * (len(a)+1)
            for i,v in enumerate(a):
                u[i] += v*b[0]
                u[i+1] += v*b[1]
            return u
        shift = n*(SHIFT-KAPPA)-y
        p = linear([shift, 1], [shift-F(2,n), 1])
        if t:
            p = linear(linear(p, [1,-t]), [1,-t])
        assert len(p) == len(m)
        if rounded:
            return sum(z * F(caps[i][int(z > 0)]) for i,z in enumerate(p) if z)
        return sum(z * (x.hi if z > 0 else x.lo) for z,x in zip(p,m))

    for y in (incoming, outgoing):
        loose, raw = value(y, True), value(y)
        assert raw <= loose < 0
        print(n, "at", y, "rounded upper", display(loose), "raw upper", display(raw))
    # A stronger optional floor. Every bisection decision uses a
    # one-sided upper and the very same vector at both endpoints.
    scale = 10**12
    l, h = int(outgoing*scale), 0
    assert value(F(l,scale)) < 0
    while h-l > 1:
        y = (l+h)//2
        if value(F(y,scale)) < 0:
            l = y
        else:
            h = y
    z = F(l, scale)
    assert z >= outgoing and value(z) < 0
    print(n, "refined strict floor", display(z,-1,12), "endpoint upper", display(value(z),1,30))
    return z


def main(after=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("energy", "trial", "blocks", "responses", "compare"):
        parser.add_argument("--"+key, type=Path)
    parser.add_argument("--pilot", action="store_true")
    parser.add_argument("--parseval", action="store_true",
                        help="use only algebraic angle estimates, with no quadrature")
    opts = parser.parse_args()
    home = opts.energy.resolve() if opts.energy else ENERGY
    trial = opts.trial or (home.parents[2] / "2026-12-10_yuand17_10de5579"
                           / "workers" / "field26" / "energy" / "trial_further.json")
    blocks, hb = read(opts.blocks or home/"integer_blocks.json")
    measurements, hr = read(opts.responses or home/"integer4.json")
    print("block SHA-256", hb)
    print("response SHA-256", hr)
    assert TABLE > T**5 * F(1, 2**81)
    angle = parseval if opts.parseval else integrals
    print("angle bounds", angle.__name__)
    roots, nominal, f, arcs = prep(home, trial, blocks, opts.pilot, angle)
    assert set(measurements) <= set(roots)
    jets = {}
    for name, item in sorted(measurements.items()):
        if not opts.pilot:
            assert item["complete"] is True
        jets[name] = root(item, roots[name], nominal[name])
    print("exterior records", len(jets), "complete", sum(len(z) == 5 for z in jets.values()))
    if opts.pilot:
        assert opts.compare is None
        for n, degree in ((224,2), (336,4)):
            trial_tail = inner_error(n, degree, F(17735), arcs)
            print("Conditional pilot interior at f=17735", n, *(display(e, 1, 25) for e in trial_tail))
        print("Pilot only. No physical bound.")
        return
    assert set(jets) == set(roots) and sum(r["signed"] for r in measurements.values()) == 13
    lead = jets["0:1:0"]
    assert lead[0].lo > F(".999")
    assert max(abs(z[0]) for t,z in jets.items() if t != "0:1:0") < F(".999")
    station = lead[1] / lead[0] + (SHIFT-KAPPA)
    assert station.hi < 0
    print("shifted slope", *station.shown())
    primary = None
    if opts.compare:
        primary, digest = read(opts.compare)
        assert primary["complete"] is True
        assert primary["ordinary"] == hb and primary["exterior"] == hr
        assert set(primary["jets"]) == set(jets)
        for name, coeff in jets.items():
            assert len(primary["jets"][name]) == 5
            for x,y in zip(coeff, primary["jets"][name]):
                overlaps(x,y)
        print("all 190 coefficient intervals intersect the primary intervals", digest)
    incoming = F("-.000037")
    for n, degree, end, t in ((224,2,F("-.0014"),F(0)),(336,4,F("-.000262"),F(".06126"))):
        m, err = totals(jets, n, degree, f, arcs)
        print(n, "interior", *(display(e, 1, 25) for e in err))
        for i,x in enumerate(m):
            print("X moment", i, *x.shown())
        if primary:
            raw = primary["rows"][str(n)]["moments"]
            assert len(m) == len(raw)
            for x,y in zip(m,raw):
                overlaps(x,y)
        signs(n, m, incoming*n, end, t)
        incoming = end/n
    print("PASS, all 42 block readings, 38 exterior records, 9 raw caps and 4 strict endpoints.")
    print("The physical floors additionally require 2/n, density monotonicity and the 158-site input.")
    if after is not None:
        after(jets, f, arcs)


if __name__ == "__main__":
    main()
