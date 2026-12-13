"""Rational heat-trace check and independent comparison with the manuscript.

This verifies the assembly of results from measurement records. Reproduce
the integer matrix measurements with run.sh as described in README.md.
All computations use the Python standard library. Do not use python -O.
"""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor, comb
from pathlib import Path
import argparse
import json
import re
import tarfile

if not __debug__:
    raise RuntimeError("Do not use python -O")

D = 1 << 50
T = 1 << 51
AERR = F(10000, D)
EPS = F(1, 10**10)
Q = 10**34
K = F("4.76124821542906")
CUT = F(-71, 2)-F(1, 1 << 20)
ANGLES = {0: 1, 6: 12, 10: 20, 12: 12, 15: 15}
CAPS = dict(zip(ANGLES, map(F, ("32.8704412981", "5.2620300237",
                                 "0.6096315546", "0.2917616116", "0.1936534238"))))
BOUNDS = tuple(map(F, ("2.06297690", "2.09653454", "2.13083802")))
MESH = F("1.911")


def decimal(x, up, digits=16):
    t = 10**digits
    a = ceil(x*t) if up else floor(x*t)
    z = str(abs(a)).zfill(digits+1)
    return ("-" if a < 0 else "")+z[:-digits]+"."+z[-digits:]


def box(lo, hi):
    assert lo <= hi
    return "["+decimal(lo, False)+", "+decimal(hi, True)+"]"


@cache
def exp_interval(x):
    """Positive Taylor series at |x|/2^r <= 1/2, order 28, geometric tail."""
    y, r = abs(x), 0
    while 2*y > 1:
        y /= 2
        r += 1
    term = lower = F(1)
    for i in range(1, 29):
        term = term*y/i
        lower += term
    upper = lower+term*y/29/(1-y/30)
    a, b = floor(lower*Q), ceil(upper*Q)
    for _ in range(r):
        a, b = a*a//Q, -((-b*b)//Q)
    if x < 0:
        a, b = Q*Q//b, -((-Q*Q)//a)
    assert 0 <= a <= b
    return F(a, Q), F(b, Q)


def powers(e):
    return exp_interval(-8*e)


def dimensions():
    # Translation characters from traces of powers of the permutation.
    # For a cycle length d|8, a fixed word is d repetitions of an
    # 8/d-site word. The phase sum over such translations is Ramanujan's.
    def coefficient(length, degree):
        return sum((-1)**a*comb(length, a)*comb(degree-5*a+length-1, length-1)
                   for a in range(degree//5+1))

    def ramanujan(d, k):
        if d == 1:
            return 1
        return d//2 if k % d == 0 else (-d//2 if (2*k) % d == 0 else 0)

    dims = {}
    for m in range(-16, 17):
        degree = 16+m
        for k in range(8):
            n = sum(ramanujan(d, k)*coefficient(8//d, degree//d)
                    for d in [1, 2, 4, 8] if degree % d == 0)
            assert n >= 0 and n % 8 == 0
            if n:
                for j in ANGLES:
                    dims["p", m, j, k] = n//8
    assert len(dims) == 1250 and sum(dims.values()) == 5*5**8

    # Independent multiplicities from representation dimensions.
    bare = dict(enumerate([4, 6, 7, 6, 3, 1]))
    grown = {j: sum(cnt for i, cnt in bare.items() if abs(i-2) <= j <= i+2)
             for j in range(8)}
    for c in range(3):
        left = bare if c == 0 else grown
        right = grown if c == 2 else bare
        for j in range(15):
            n = sum(left[x]*right[y] for x in left for y in right
                    if abs(x-y) <= j <= x+y)
            if not n:
                continue
            if c == 1:
                dims["a", c, j, 0] = n
            else:
                trace = (-1)**j*sum(left[x] for x in left if 2*x >= j)
                for p in (-1, 1):
                    assert (n+p*trace) % 2 == 0 and n+p*trace >= 0
                    if n+p*trace:
                        dims["a", c, j, p] = (n+p*trace)//2
        assert sum(n*(2*j+1) for (t, x, j, _), n in dims.items()
                   if t == "a" and x == c) == 137**2*5**c
    assert len(dims) == 1313
    assert sum(n for key, n in dims.items() if key[0] == "a") == 67399
    return dims


def records(path):
    if path.is_dir():
        for file in sorted(path.glob("*.json")):
            yield json.loads(file.read_bytes())
    else:
        with tarfile.open(path, "r:*") as archive:
            for member in archive:
                if member.isfile() and member.name.endswith(".json"):
                    yield json.loads(archive.extractfile(member).read())


def verify_batch(path):
    """Check the published archive digest or the original batch logs."""
    assert path.is_file()
    found = {}
    with tarfile.open(path, "r:*") as archive:
        for member in archive:
            if member.isfile():
                assert member.name not in found
                found[member.name] = archive.extractfile(member).read()
    if "full/status.txt" not in found:
        manifest = Path(__file__).resolve().parents[1] / "records" / "SHA256SUMS"
        digest = sha256(path.read_bytes()).hexdigest()
        if digest + "  thermal.tar.gz" not in manifest.read_text().splitlines():
            raise SystemExit("Missing batch logs and no match for the published thermal.tar.gz digest.")
        print("Published thermal.tar.gz SHA-256 verified. This archive contains no batch logs.")
        return
    assert found["full/status.txt"].strip() == b"0"
    meta = found["full.log"].decode()
    assert "Batch status 0" in meta and "Exit status: 0" in meta
    for script in ["blocks.py", "measure.py", "rigorous.cpp"]:
        program = Path(__file__).with_name(script).read_bytes().replace(b"\r\n", b"\n")
        assert sha256(program).hexdigest()+"  "+script in meta
    logfiles = sorted(n for n in found if re.fullmatch(r"full/shard-\d+\.log", n))
    assert len(logfiles) == 6
    passed = set()
    for name in logfiles:
        log = found[name].decode()
        lines = [s.split() for s in log.splitlines() if s.startswith("pass ")]
        assert f"PASS {len(lines)} blocks" in log and "Exit status: 0" in log
        for parts in lines:
            label = parts[1]
            assert label not in passed
            row = json.loads(found["full/"+label+".json"])
            assert label == ".".join(map(str, row["key"]))
            assert list(map(int, parts[2:6])) == [row[field] for field in
                                                   ["n", "rank", "maxsq", "l1defect"]]
            passed.add(label)
    assert len(passed) == 1313
    rss = [int(line.split()[1]) for line in found["full/rss.txt"].decode().splitlines()[1:]]
    print("batch logs and all measurement records agree, sampled aggregate RSS KiB", max(rss))


def load(path, aux_only):
    dims = dimensions()
    if aux_only:
        dims = {k: v for k, v in dims.items() if k[0] == "a"}
    levels, stats = {}, {}
    for row in records(path):
        key = tuple(row["key"])
        if aux_only and key[0] != "a":
            continue
        assert key not in levels and dims[key] == row["n"]
        n, k = row["n"], row["rank"]
        assert 0 <= k <= n and len(row["centers"]) == k
        assert all(type(row[name]) is int for name in
                   ("n", "rank", "tau", "l1defect", "maxsq", "omitted_num", "omitted_den"))
        assert all(type(center) is int for center in row["centers"])
        assert 0 <= row["l1defect"] < D and row["maxsq"] >= 0
        assert F(2*row["maxsq"], T**2) < (EPS-AERR)**2
        lower = F(row["tau"]-row["l1defect"], D)-AERR
        assert lower == F(row["omitted_num"], row["omitted_den"])
        assert lower > (F(-71, 2) if key[0] == "p" else 5)
        vals = [(F(x, D)-EPS, F(x, D)+EPS) for x in row["centers"]]
        assert all(b < c for (_, b), (c, _) in zip(vals, vals[1:]))
        assert not vals or vals[-1][1] < (CUT if key[0] == "p" else lower)
        levels[key] = vals
        stats[key] = n, k, lower, row["maxsq"], F(row["l1defect"], D)
    assert levels.keys() == dims.keys(), (len(levels), len(dims))
    for kind in sorted(set(k[0] for k in levels)):
        rows = [s for k, s in stats.items() if k[0] == kind]
        n, k, lower, maxsq, defect = zip(*rows)
        print("family", kind, "blocks", len(n), "dimension sum", sum(n), "rank sum", sum(k),
              "maximum n", max(n), "min omitted lower", decimal(min(lower), False),
              "maximum sum of squared residual units", max(maxsq),
              "maximum defect", decimal(max(defect), True))
    return levels, dims


def heat(selected, n, offset, threshold):
    lo = sum((powers(h+offset)[0] for _, h in selected), F(0))
    hi = sum((powers(l+offset)[1] for l, _ in selected), F(0))
    assert len(selected) <= n
    return lo, hi+(n-len(selected))*powers(threshold+offset)[1]


def auxiliary(levels, dims):
    out = []
    for c in range(3):
        selected = []
        n = k = 0
        for key in levels:
            if key[:2] != ("a", c):
                continue
            weight = 2*key[2]+1
            selected.extend(levels[key]*weight)
            n += dims[key]*weight
            k += len(levels[key])
        assert n == 137**2*5**c
        lo, hi = heat(selected, n, F(0), F(5))
        assert 0 < lo <= hi
        assert (hi <= BOUNDS[c] if c != 1 else lo >= BOUNDS[c])
        print("auxiliary", c, "dimension", n, "reduced roots", k, "selected including spin",
              len(selected), "M", box(lo, hi))
        out.append((lo, hi))
    return out


def direct(levels, dims):
    # All 33 magnetizations and all nonempty momenta, no inferred copies.
    a8 = F(0)
    for j, weight in ANGLES.items():
        selected = []
        sectors = Counter()
        n = 0
        for key in levels:
            if key[0] != "p" or key[2] != j:
                continue
            _, m, _, k = key
            twin = levels["p", -m, j, (-k) % 8]
            assert len(twin) == len(levels[key])
            assert all(max(a, x) <= min(b, y) for (a, b), (x, y) in zip(levels[key], twin))
            selected.extend(levels[key])
            if levels[key]:
                sectors[m] += len(levels[key])
            n += dims[key]
        assert n == 5**8
        lo, hi = heat(selected, n, 8*K, CUT)
        assert hi < CAPS[j]
        a8 += weight*hi/60
        print("direct angle", j, "low counts", dict(sorted(sectors.items())),
              "total", len(selected), "F8", box(lo, hi))
    print("direct A8 <=", decimal(a8, True))
    assert a8 < MESH
    return a8


def read_reference(directory):
    records = {}
    for m in [0, 1]:
        src = directory/f"eight_m{m}.txt"
        for line in src.read_text(encoding="utf-8-sig").splitlines():
            if not line.startswith("{"):
                continue
            row = json.loads(line)
            key = ("p", row["mag"], row["angle"], row["k"])
            assert row["mag"] == m and key not in records
            records[key] = (row["dim"], [(F(a, 10**9), F(b, 10**9)) for a, b in row["low"]])
    return records


def compare_paper(directory, papers, levels, dims):
    source = read_reference(directory)
    selected = {j: [[], []] for j in ANGLES}
    checked = count = 0
    for m in (0, 1):
        for j in ANGLES:
            if m and j == 0:
                continue
            for k in range(8 if m else 5):
                key = ("p", m, j, k)
                n, rec = source[key]
                assert n == dims[key] and len(rec) == len(levels[key])
                assert all(l <= a <= b <= h < CUT
                           for (l, h), (a, b) in zip(rec, levels[key]))
                checked += 1
                count += len(rec)
                selected[j][m].extend(rec*(2 if not m and k not in (0, 4) else 1))
    assert checked == 57
    print("published physical checks", checked, "isolated levels enclosed", count)
    a, b, c = sorted(selected[0][0])
    assert [v[1] for v in (a, b, c)] == list(map(F, ["-38.521865010", "-37.976293765", "-36.887762392"]))
    for m, e in enumerate([a, b, c], 1):
        margin = a[0]+F(m*m, 4)-e[1]
        assert margin > 0
        print("field guard |m| =", m, "margin", decimal(margin, False, 9))
    for path in papers:
        lines = path.read_text(encoding="utf-8").splitlines()
        table = {}
        for line in lines:
            if not re.search(r"\d{11}", line) or line.count("&") != 7:
                continue
            parts = [s.strip() for s in line.replace("\\", "").split("&")]
            if parts[2] not in ("0", "1") or not re.fullmatch(r"\d{11}", parts[3]):
                continue
            m = int(parts[2])
            if m == 0:
                j = int(parts[0])
                assert int(parts[1]) == ANGLES[j] and F(parts[7]) == CAPS[j]
            else:
                assert not parts[0] and not parts[1] and not parts[7]
            assert (j, m) not in table
            table[j, m] = sorted(F(-int(v), 10**9) for v in parts[3:7] if v)
        assert len(table) == 9
        for (j, m), endpoints in table.items():
            assert endpoints == sorted(l for l, _ in selected[j][m])
        print("table matches", path.name, "rows", len(table))

    for j in ANGLES:
        extra = [b, b, c, c, c, c] if not j else [c, c]
        rec = selected[j][0]+selected[j][1]*2+extra
        upper = heat(rec, 5**8, 8*K, CUT)[1]
        assert upper <= CAPS[j] and ceil(upper*10**10) == CAPS[j]*10**10
        print("paper angle", j, "rounded upper", decimal(upper, True, 10))
    tab = sum(ANGLES[j]*CAPS[j] for j in ANGLES)/60
    assert tab == F(1146133733707, 600000000000) < MESH
    print("paper A8 <=", tab)


def character_and_bond():
    # The difference of consecutive character averages is a sum of
    # geometric sums for the 2nd, 3rd and 5th roots of unity minus 1.
    # The floor expression increments by one for every 30 spins.
    for s in range(30):
        d = lambda x: 1-x+x//2+x//3+x//5
        assert d(s) >= 0 and d(s+30) == d(s)+1
        if s:
            assert d(s)-d(s-1) == sum(int(s % a == 0) for a in (2, 3, 5))-1
    assert d(0) == 1
    # Characteristic polynomial det(xI-A) of each transverse exchange
    # block, via the tridiagonal recurrence on squared bond amplitudes.
    for m in range(5):
        squares = []
        for a in range(m, 4):
            b = m+4-a
            squares.append(F((4-a)*(a+1)*b*(5-b), 4))
        previous, poly = [1], [0, 1]
        for q in squares:
            new = [0]+poly
            for i, c in enumerate(previous):
                new[i] -= q*c
            previous, poly = poly, new
        if m == 0:
            assert poly == [0, 88, 0, -26, 0, 1]  # x(x^2-4)(x^2-22)
        else:
            assert sum(squares) == [0, 21, 12, 4, 0][m] < 22
    print("character residues and transverse norm sqrt(22) checked")


def close():
    character_and_bond()
    h, y = F("1.0182"), F("0.966")
    m0, m1, m2 = BOUNDS
    signed = m2-(h+y)*m1+h*y*m0
    assert signed == F("-0.00000051939372") < 0
    assert 0 < y**8 < h**8 < MESH and h**8+y**8 > MESH
    endpoint = lambda z: z**28+(MESH-z)**28
    assert endpoint(h**8) > endpoint(y**8)
    scalar = endpoint(h**8)
    u, c = F(2, 75), F("4.7")
    assert c*c > 22 and u*u < 2
    chi = 1/(1-u*u/2)-1
    a, r = exp_interval(8*c*chi-u)[1], exp_interval(-224*u)[1]
    assert a < F("0.9868") and r < F("0.003")
    print("signed quadratic form <=", signed, "scalar trace <=", decimal(scalar, True))
    print("imaginary twist factors <=", decimal(a, True), decimal(r, True))
    den = 1-F(".9868")**224*(3+2*F(".003")/F(".997"))
    assert den > 0 and scalar/den < F("67.119056810") < F("67.3")
    print("denominator >=", decimal(den, False),
          "F224(8) <=", decimal(scalar/den, True),
          "slack >=", decimal(F("67.3")-scalar/den, False))


def compare_replay(folder, moments):
    names = {"aux.json", "aux.log", "eight.json", "eight.log"}
    if folder.is_dir():
        docs = {n: (folder/n).read_bytes() for n in names}
    else:
        docs = {}
        with tarfile.open(folder, "r:*") as archive:
            for member in archive:
                name = Path(member.name).name
                if member.isfile() and name in names and Path(member.name).parent.name == "logs":
                    assert name not in docs
                    docs[name] = archive.extractfile(member).read()
        assert docs.keys() == names
    for name, task in (("aux", "boundary"), ("eight", "physical")):
        meta = json.loads(docs[name+".json"])
        assert meta["status"] == 0 and meta["command"] == ["replay/build_step.py", task]
        assert meta["sha256"] == sha256(docs[name+".log"]).hexdigest()
        print("replay passed", name, "pid", meta["pid"], "seconds", meta["seconds"],
              "log SHA-256", meta["sha256"])
    text = docs["aux.log"].decode("utf-8")
    rows = re.findall(r"^M\s+(\d)\s+([0-9]+e-15)\s+([0-9]+e-15)", text, re.M)
    assert len(rows) == 3 and "PASS 63 blocks" in text
    for c, (key, a, b) in enumerate(rows):
        lo, hi = moments[c]
        assert int(key) == c and F(a) <= lo <= hi <= F(b)
    print("all new auxiliary intervals inside the replayed intervals")
    text = docs["eight.log"].decode("utf-8")
    rows = re.findall(r"^angle\s+(\d+)\s+F8 upper in 1e-10\s+(\d+)", text, re.M)
    assert len(rows) == 5 and {int(j): F(int(u), 10**10) for j, u in rows} == CAPS
    assert "0 checked blocks 25" in text and "1 checked blocks 32" in text
    assert "A8 upper in 1e-10 19102228895" in text
    print("all five published upper bounds equal the replayed ceilings")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("measurements", type=Path, nargs="?")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--paper", type=Path, action="append", default=[])
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--check-batch", action="store_true")
    parser.add_argument("--aux-only", action="store_true")
    args = parser.parse_args()
    if args.check_batch and (not args.measurements or args.aux_only):
        parser.error("--check-batch requires a complete measurement archive")
    if not args.measurements:
        close()
        print("Scalar implication only")
        return
    if args.check_batch:
        verify_batch(args.measurements)
    vals, dims = load(args.measurements, args.aux_only)
    moments = auxiliary(vals, dims)
    if args.aux_only:
        print("Auxiliary blocks only")
        return
    direct(vals, dims)
    if args.source:
        compare_paper(args.source, args.paper, vals, dims)
    if args.replay:
        compare_replay(args.replay, moments)
    close()
    print("PASS all 1250 physical and 63 auxiliary measurement records")


if __name__ == "__main__":
    main()
