"""Strict energy signs directly from the D111 and D988 raw enclosures.

Requires a valid seed at ten sites and genuine matrix measurements.
No thermal-trace data, floating-point arithmetic or script imports.
The default test does not require cone bounds on local insertions.
Run python -B endpoint.py [--short path] [--records directory].
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

ROOT = Path(__file__).resolve().parents[2]
SMALL = ROOT / "workers/local/short_rings.json"
MEDIUM = ROOT / "checks/relay_blocks"
TENSORS = {
    "p111_36": "b3f692ac5acf3d5f166ab1f944e1dd66daff2c23f84f9aa4c46ae0ce1014dbc1",
    "b988": "a952ac19db2f40c2b0ed5a11bdb2317a8f8b6cbf5cb170d42828f478b4035a9a",
}
K = Q("4.76124821542906")
S = 1 << 62
U = 1 << 96
q, c = Q(".364"), Q(".42")
# Each outgoing energy is -h / 1,000,000. Only the endpoints are needed.
EARLY = ((12, 277800), (14, 233200), (16, 200100), (18, 174200), (20, 153900),
         (24, 125900), (28, 106700), (32, 91000), (36, 81500), (38, 83400))
MIDDLE = ((40, 77100), (42, 72600), (44, 68400), (46, 64500), (48, 60900),
          (50, 57600), (52, 54500), (54, 51600), (56, 48900), (58, 46200),
          (60, 43700), (62, 41300), (64, 39000), (68, 34700), (72, 30900),
          (78, 25900), (86, 20600), (100, 14100), (122, 8700), (146, 6300))


def up(x):
    return Q(-((-x * U) // 1), U)


def root(x):
    assert x >= 0
    return Q(1 + isqrt((x.numerator << 192) // x.denominator), U) if x else Q(0)


def sectors(name):
    raw = (ROOT / "checks" / (name + ".json")).read_bytes()
    assert sha256(raw).hexdigest() == TENSORS[name]
    d = {int(k): v for k, v in json.loads(raw)["d"].items()}
    ans = {}
    for s in range(2 * max(d) + 1):
        size = sum(d[i] * d[j] for i in d for j in d if abs(i-j) <= s <= i+j)
        fixed = (-1)**s * sum(d[i] for i in d if 2 * i >= s)
        for sign in (-1, 1):
            n, rem = divmod(size + sign * fixed, 2)
            assert not rem and n >= 0
            if n:
                ans[s, sign] = n
    D = 111 if name == "p111_36" else 988
    assert sum((2*s+1)*n for (s, _), n in ans.items()) == D**2
    return ans


def signs(n, previous, h, moments):
    incoming, outgoing = n * previous, Q(-h, 10**6)
    assert n % 2 == 0 and incoming < outgoing
    assert all(a <= b for a, b in moments) and moments[0][0] > 0
    # Maximize the two raw quadratic tests over independent moment intervals.
    def upper(y):
        d = Q(2, n)
        poly = (y * (y+d), -2*y-d, 1)
        return sum(k * interval[k > 0] for k, interval in zip(poly, moments, strict=True))
    lhs, rhs = upper(incoming), upper(outgoing)
    print(n, h, -lhs * 10**12 // 1, -rhs * 10**12 // 1, flush=True)
    assert max(lhs, rhs) < 0, (n, up(lhs), up(rhs))
    return outgoing/n


def short(path):
    data = json.loads(path.read_bytes())
    assert data["sha"] == TENSORS["p111_36"] and data["moment_denominator"] == 2**176
    dims = sectors("p111_36")
    assert sorted(data["sector_order"]) == sorted([s, e, z] for (s, e), z in dims.items())
    seed = K - Q("4.795")
    for n, h in EARLY:
        raw = data["results"][str(n)]["outer_numerators"]
        assert len(raw) == 3 and all(type(x) == int for row in raw for x in row)
        seed = signs(n, seed, h, [tuple(Q(x, 2**176) for x in row) for row in raw])
    return seed


def bounds(record, b, v, w):
    r, h, d = [record[k] for k in ("r", "h", "d")]
    assert 1 <= d <= 7500 and 0 <= h <= r <= min(d, 300)

    def read(key, needed=True):
        x = record[key] if needed else 0
        assert type(x) == int and x >= 0
        return Q(x, S)

    g = read("gram")
    res = read("res")
    eta, delta = Q(".501") * g, Q("1.415") * res
    assert 0 <= max(g, delta) < Q("1e-10")
    # Cauchy--Schwarz for the two independently rounded rectangular factors.
    assert len(record["ll"]) == 2
    assert all(type(x) == int and 0 <= x * 1000 < 2**50 for x in record["ll"])
    j = Q(1500, 2**26)  # since d*r <= 7500*300
    assert Q(371, 1024)+Q(".001")+Q(d,S)+Q(d,2**51)+(Q("2.002")+j)*j < q

    X = record.get("lambda", [])
    assert len(X) == r and not record.get("lambda_e", 0)
    assert all(type(x) == int and abs(x) <= S and (abs(x) > c*S) == (i<h)
               for i, x in enumerate(X))
    H = record.get("H", [])
    assert len(H) == r and all(len(row) == r for row in H)
    assert all(type(t) == int for row in H for t in row)
    for key in ("M", "V", "W", "C"):
        z = record.get(key, [])
        assert len(z) == (h if key == "C" else r) and all(type(t) == int for t in z)
    # Conversion from measured columns to the polar isometry.
    def err(key, norm):
        return read(key+"_e", r) + norm * (2+eta) * eta

    eH, eM, eV, eW = err("H", b), err("M", b*b), err("V", v), err("W", w)
    # Upper bounds on projected squared norms for the derivative test.
    M = [Q(x, S) + eM for x in record.get("M", [])]
    assert all(t >= 0 for t in M)
    z, projection = read("z", h), Q("1.001") * read("proj", h)
    residual = read("dual", h) + b * eta + delta * projection
    mixed = (2*b*(eta*z+root(h)*projection) + Q("4.01")*z*projection
             + residual**2 / (c-q))
    eC = read("C_e", h)
    Hnorm = root(Q(sum(t*t for row in H for t in row), S*S))
    f = read("tt")**2
    rho = max([q] + [Q(abs(x), S) for x in X])
    return delta, f, rho, M, eH, eV, eW, Hnorm, mixed, eC


def central(record, n):
    """All three centers at the common denominator S**n. No rounding."""
    X, H = record.get("lambda", []), record.get("H", [])
    k = n-4
    power = [x**(k+1) for x in X]
    norm = sum(t*x**3 for t, x in zip(power, X))
    mean, second = 0, 0
    for i, (x, t) in enumerate(zip(X, power)):
        mean += S*x*t*H[i][i]
        second += S*x*t*record["V"][i] + S*S*t*record["W"][i]
        if i < record["h"]:
            second += 2*S*S*t*record["C"][i]
        for j in range(i+1):
            if x == X[j]:
                z = (k+1)*x**k
            else:
                z, rem = divmod(t - power[j], x - X[j])
                assert rem == 0
            assert z >= 0
            weight = H[i][j]**2 + (H[j][i]**2 if i != j else 0)
            second += S*S*z*weight
    return norm, n*mean, n*second


def radii(record, n, data, b, v, w):
    """Exact error estimates with Taylor remainder and one long power."""
    delta, f, rho, M, eH, eV, eW, Hnorm, mixed, eC = data
    X, h, r = record.get("lambda", []), record["h"], record["r"]
    k = n - 4
    assert 36 <= k <= 176 and n * delta < Q(1,2)
    # D controls one-insertion derivatives and errors in diagonal entries.
    D = root(Q(sum(x**(2*k-2) for x in X), S**(2*k-2))+f*q**(2*k-4))

    def single(p, norm, radius):
        change = p*delta*D + p*(p-1)*delta**2
        return norm*(change+f*q**(p-2)) + radius*D

    norm = single(n, 1, 0)
    mean = single(n-2, b, eH)
    contact = single(n-2, v, eV) + single(n-3, w, eW)
    # Every first-order double insertion derivative has a power >= ell
    # directly next to B. Bound that pair in Frobenius norm.
    ell = (k+1)//3
    assert 3 * ell >= k-1 and ell >= 1
    weighted = sum(x**(2*ell)*m for x,m in zip(X,M)) / Q(S**(2*ell))
    long_pair = root(weighted + b*b*f*q**(2*ell-2))
    change = (k+1)*(k*delta*b*long_pair + k*(k-1)*delta**2*b*b)
    kept = (k+1)*rho**k * eH * (2*Hnorm + eH)
    tail = (k+1)*f*q**(k-2)*b*b
    cross = 2*((r-h)*b*b*c**k/(1-q/c) + h*b*b*q**(k+1)/(c-q)
               + rho**(k+1)*mixed + D*eC)
    return up(norm), up(n*mean), up(n*(contact+change+kept+tail+cross))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--short", type=Path, default=SMALL)
    parser.add_argument("--records", type=Path, default=MEDIUM)
    parser.add_argument("--cone", action="store_true", help="use the separately certified sharper norms")
    parser.add_argument("--terminal", type=int, choices=(158,164,166), default=158)
    args = parser.parse_args()
    norms = (Q("1.041"),Q("4.201"),Q("8.495")) if args.cone else (9,81,162)
    print("n, outgoing deficit in 1e-6, lower bounds on -1e12 times incoming and outgoing raw tests")
    density = short(args.short)
    lengths = MIDDLE + ((args.terminal, 37*args.terminal),)
    sums = {n: [0, 0, 0] for n,_ in lengths}
    errors = {n: [Q(0), Q(0), Q(0)] for n,_ in lengths}
    dims = sectors("b988")
    assert len(dims) == 37
    for (s,e), d in dims.items():
        file = args.records / f"s{s}e{e}.json"
        a = json.loads(file.read_bytes())
        assert a["v"] == [s,e] and a["d"] == d
        data = bounds(a, *norms)
        for n, _ in lengths:
            for i, x in enumerate(central(a,n)):
                sums[n][i] += (2*s+1)*x
            for i, x in enumerate(radii(a,n,data,*norms)):
                errors[n][i] += (2*s+1)*x
    for n,h in lengths:
        terms = [Q(x, S**n) for x in sums[n]]
        intervals = [(x-z, x+z) for x,z in zip(terms,errors[n])]
        density = signs(n, density, h, intervals)
    assert density == Q("-.000037")
    print("PASS from 10 through", args.terminal, "with strict density >", density, "norms", *norms)


if __name__ == "__main__":
    main()
