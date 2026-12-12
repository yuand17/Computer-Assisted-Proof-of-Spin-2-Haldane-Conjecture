"""Recompute signed endpoint margins from outward-rounded raw moments.

No arguments checks the three published traces with exact rationals.
To export a new table, run from the pinned proof directory and redirect
stdout. Provide the fresh short.log, the original 37-block directory
and the new 37-block directory with two remeasured blocks, in that order.
"""
import csv
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
SCALE = 10**24
FIELDS = "run N h m0_lo m0_hi m1_lo m1_hi m2_lo m2_hi".split()
LOGS = {"default": "original", "A": "cone", "B": "refined"}


def export(short, original, refined):
    import json
    sys.path.insert(0, str(Path.cwd() / "workers/relay2"))
    import endpoint as ep

    def write(run, n, h, intervals):
        row = [run, n, h]
        for lo, hi in intervals:
            row.extend([lo * SCALE // 1, -((-hi * SCALE) // 1)])
        print(*row, sep="\t")

    seed = json.loads(short.read_bytes())
    assert seed["moment_denominator"] == 2**176
    print(*FIELDS, sep="\t")
    for run in LOGS:
        for n, h in ep.EARLY:
            raw = seed["results"][str(n)]["outer_numerators"]
            write(run, n, h, [(Q(a, 2**176), Q(b, 2**176)) for a, b in raw])
        norms = (Q("1.041"), Q("4.201"), Q("8.495")) if run == "A" else (9, 81, 162)
        directory = refined if run == "B" else original
        blocks = []
        for (s, e), dim in ep.sectors("b988").items():
            record = json.loads((directory / f"s{s}e{e}.json").read_bytes())
            assert record["v"] == [s, e] and record["d"] == dim
            blocks.append((2*s+1, record, ep.bounds(record, *norms)))
        assert len(blocks) == 37
        lengths = ep.MIDDLE if run == "default" else ep.MIDDLE + ((164, 6068),)
        for n, h in lengths:
            center, radius = [0]*3, [0]*3
            for weight, record, data in blocks:
                for i, x in enumerate(ep.central(record, n)):
                    center[i] += weight*x
                for i, x in enumerate(ep.radii(record, n, data, *norms)):
                    radius[i] += weight*x
            m = [Q(x, ep.S**n) for x in center]
            write(run, n, h, [(x-r, x+r) for x, r in zip(m, radius)])


def check(path):
    with path.open() as stream:
        reader = csv.reader(stream, delimiter="\t")
        assert next(reader) == FIELDS
        rows = list(reader)
    assert len(rows) == 92
    for run, log in LOGS.items():
        lines = (HERE / "logs" / f"medium_{log}.log").read_text().splitlines()
        expected = [list(map(int, line.split())) for line in lines if line[:1].isdigit()]
        data = [list(map(int, row[1:])) for row in rows if row[0] == run]
        assert len(data) == len(expected) == (30 if run == "default" else 31)
        density = Q("4.76124821542906") - Q("4.795")
        last = 10
        for (n, h, *values), record in zip(data, expected, strict=True):
            assert len(values) == 6 and values[0] > 0 and n > last and n % 2 == 0
            bounds = list(zip(values[::2], values[1::2]))
            assert all(a <= b for a, b in bounds)
            incoming, outgoing = n*density, Q(-h, 10**6)
            assert incoming < outgoing

            def margin(y):
                d = Q(2, n)
                coefficients = (y*(y+d), -2*y-d, 1)
                upper = sum(max(k*a, k*b) for k, (a, b) in zip(coefficients, bounds))
                return -upper * 10**12 // SCALE

            left, right = margin(incoming), margin(outgoing)
            assert [n, h, left, right] == record, (run, n, left, right, record)
            if n >= 146:
                print(run, n, "incoming", left, "outgoing", right)
            if run == "default" and n == 146:
                assert left > 0 and right < 0
                print("Default failure reproduced. No bound propagated past this test.")
                break
            assert min(left, right) > 0
            density, last = outgoing/n, n
        else:
            assert run != "default" and last == 164 and density == Q("-0.000037")
            print(run, "PASS 62 signs, conditional on the moment intervals and seed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if len(sys.argv) == 4:
        export(*map(Path, sys.argv[1:]))
    elif len(sys.argv) in (1, 2):
        check(Path(sys.argv[1]) if len(sys.argv) == 2 else HERE / "moments.tsv")
    else:
        raise SystemExit("moments.py [TABLE | SHORT ORIGINAL REFINED]")
