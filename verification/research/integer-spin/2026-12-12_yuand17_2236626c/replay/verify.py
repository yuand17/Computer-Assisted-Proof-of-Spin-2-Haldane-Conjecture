"""Replay the saved scalar implications for the ordinary-purity proof.

Python 3.11+, standard library only. This does not regenerate large matrices.
Proof inputs are the recorded enclosures listed in the accompanying text.
A malformed, missing, mismatched or partial record must fail the checks.
"""
from fractions import Fraction as F
from hashlib import sha256
import json
import io
from contextlib import redirect_stdout
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions are mandatory")
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT/"results"
R194 = RESULTS/"relay194"
PRIMARY = RESULTS/"primary"
AUDIT = RESULTS/"audit"
MEDIUM = R194/"workers/relay2/records"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def log(folder,tag):
    text = (folder/"logs"/(tag+".log")).read_text(encoding="utf-8-sig")
    assert text.rstrip().endswith(" rc 0"), tag
    return text


def inputs():
    num = re.findall(r"^step, maximum ratio in 1e-8 units [0-9]+ ([0-9]+)$",
                     log(AUDIT,"v10"),re.M)
    assert num and int(num[-1])<17_590_000_000
    print("Recorded 10-site row ratio gives E10 > -47.950")
    small = json.loads((ROOT/"workers/local/short_rings.json").read_bytes())
    run = log(AUDIT,"d111")
    other = json.loads(run[run.index("{"):run.rindex("}")+1])
    for k in ("sha","moment_denominator","sector_order","results"):
        assert small[k]==other[k]
    print("Short trials: all 14 raw interval records agree")
    outputs = "\n".join(log(R194,t) for t in ["rpilot"]+[f"re{i}" for i in range(8)])
    pitches = "\n".join(log(R194,"suggest"+t) for t in ("lo","mi","hi"))
    records = list(MEDIUM.glob("s*e*.json"))
    assert len(records)==37
    used = {name:digest(ROOT/"workers"/folder/name)
            for folder,name in [("local","magnetic.py"),("relay2","matrix.py"),
                                ("relay2","balls.py"),("relay2","angular.py")]}
    for path in records:
        obj = json.loads(path.read_bytes())
        label = str(tuple(obj["v"]))
        assert obj["sources"]==used and obj["tensor"]==digest(ROOT/"checks/b988.json")
        assert "saved "+label+" "+digest(path)+" " in outputs
        assert any(line.startswith(label+" ") and line.endswith(obj["proposal"])
                   for line in pitches.splitlines())
    print("All 37 intermediate sectors are bound to their measurements and proposals")
    for tag in ("geom","cone","abs","physical","shuffle","index","direct"):
        log(PRIMARY,tag)
    batches = [log(PRIMARY,"ob"+str(i)) for i in range(6)]
    assert sum(t.count(" done bound ") for t in batches)==41
    ex = [log(PRIMARY,"ex"+str(i)) for i in range(6)]
    complete = re.findall(r"^(\d+:-?1:\d+) COMPLETE ", "\n".join(ex), re.M)
    assert len(set(complete))==len(complete)==38
    assert set(complete)==set(json.loads((PRIMARY/"workers/energy/integer4.json").read_bytes()))
    print("Long trials: 41 nonempty ordinary blocks and 38 separate root calculations")
    dots = [log(RESULTS/"strict",f"reob{i}") for i in range(6)]
    matches = re.findall(r"^(\d+) (-?1) MATCH$", "\n".join(dots), re.M)
    assert len(matches)==42 and set(matches)=={(str(i),p) for i in range(21) for p in ("-1","1")}
    labels = [log(RESULTS/"strict","reex"+i) for i in ("00","01","2","3","4","5","6")]
    signed = re.findall(r"^(\d+:-?1:\d+) MATCH ", "\n".join(labels), re.M)
    assert sorted(signed)==sorted(complete)
    print("Signed-integer remeasurements match all 42 blocks and 38 roots")


def middle():
    p = subprocess.run([sys.executable,"-B",str(ROOT/"workers/relay2/endpoint.py"),
                        "--records",str(MEDIUM),"--terminal","164"],
                       check=True,capture_output=True,text=True)
    rows = [list(map(int,line.split())) for line in p.stdout.splitlines()
            if re.match(r"^\d+ ",line)]
    assert len(rows)==31 and all(a>0 and b>0 for _,_,a,b in rows)
    assert all(n<m for (n,*_), (m,*_) in zip(rows,rows[1:]))
    assert rows[-1][:2]==[164,6068]
    print("All 62 intermediate signs pass. Minimum certified margin in 1e-12 units:",
          min(min(row[2:]) for row in rows))
    return -F(rows[-1][1],10**6*rows[-1][0])


def pressure():
    import one_width
    import one_sign
    data = log(AUDIT,"compression")
    pure = log(RESULTS/"review","warmint")
    assert [l for l in data.splitlines() if l.startswith("M ")]==[
             l for l in pure.splitlines() if l.startswith("M ")]
    assert "PASS 63 blocks" in data
    raw = {int(j):(F(a),F(b)) for j,a,b in re.findall(r"^M (\d) (\S+) (\S+)$",data,re.M)}
    assert set(raw)=={0,1,2} and all(0<l<=h for l,h in raw.values())
    assert raw[0][1]<=F("2.06297690") and raw[1][0]>=F("2.09653454") and raw[2][1]<=F("2.13083802")
    short = log(AUDIT,"singlephys")
    assert "0 checked blocks 25 " in short and "1 checked blocks 32 " in short
    # Only the angular sum is used. The old script's optional energy check
    # uses a different rounding, unnecessary in the algebraic-angle route.
    lines = io.StringIO()
    with redirect_stdout(lines):
        one_width.seam()
    actual = lines.getvalue().strip().splitlines()
    assert len(actual)==6 and actual==[line for line in short.splitlines()
                                      if line.startswith(("angle ","A8 upper "))]
    print(*actual,sep="\n")
    one_sign.run()
    return F("67.3")


def main():
    assert len(sys.argv)==1
    sys.path[:0] = [str(ROOT/"workers"/s) for s in ("powers2","pressure2")]
    print("SCALAR REPLAY using recorded measurement bounds, no matrix regeneration",flush=True)
    inputs()
    density = middle()
    import long_signs
    x224,x312,x336,slope = long_signs.run(incoming=density)
    assert x224 == F("-.00132") and x312 == F("-.000261") and slope < 0
    w = pressure()
    import plain
    cost = plain.proof(312,261,96,448,plain.ROWS,warm=w,x224=-x224)
    assert cost<=6890
    # Independent second schedule. Its root verifier compares integer powers.
    sharper = ROOT/"workers/powers2/fresh.py"
    proc = subprocess.run([sys.executable,"-B",str(sharper),"6200"],
                          check=True,capture_output=True,text=True)
    assert "all cases: gap > 1 / 6200" in proc.stdout
    print(proc.stdout,end="")
    print("All scalar implications passed. Given the matrix enclosures and analytic lemmas,")
    print("the full first gap exceeds J/6200 on every even periodic ring of length >= 4.")


if __name__=="__main__":
    main()
