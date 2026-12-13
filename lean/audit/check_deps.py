"""Inspect the declaration names and axioms of Lean's pinned NDJSON export."""
import json
import sys

known = {0: ""}
theorems, axioms = set(), set()
with open(sys.argv[1], "rb") as stream:
    for line in stream:
        if line.startswith(b'{"in":'):
            record = json.loads(line)
            part = record.get("str", record.get("num"))
            word = part.get("str", str(part.get("i")))
            parent = known[part["pre"]]
            known[record["in"]] = (parent + "." if parent else "") + word
        elif line.startswith(b'{"axiom":'):
            axiom = json.loads(line)["axiom"]
            assert not axiom["isUnsafe"]
            axioms.add(known[axiom["name"]])
        elif line.startswith(b'{"thm":'):
            thm = json.loads(line)["thm"]
            theorems.add(known[thm["name"]])
print("Exported theorem count", len(theorems))
print("Exported axioms", *sorted(axioms))
assert axioms == {"propext", "Classical.choice", "Quot.sound"}
expected = set(sys.argv[2:])
for name in sorted(expected):
    print("Endpoint", name, "present" if name in theorems else "MISSING")
    assert name in theorems
if "IndependentAudit.last_two_steps" in expected and "IndependentAudit.audit" not in expected:
    for name in ["Haldane.Model.physical_order", "Haldane.Model.spatial_spectrum",
                 "Haldane.Model.space_trace"]:
        assert name in theorems
        print("Earlier result present:", name)
    late = {"SpinTwoRing.periodic_gap", "Haldane.Model.periodic_gap",
            "Haldane.Model.uniform_full_gap", "Haldane.SpinTwo.periodic_gap",
            "Haldane.SpinTwo.gap_from_four_bounds", "Haldane.uniform_margin",
            "Haldane.Cert.finite_cases", "Haldane.start_cases", "IndependentAudit.audit"}
    assert not theorems & late, theorems & late
    print("Absent from the pre-certificate export:", *sorted(late))
