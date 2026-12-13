"""Negative controls. Run after the normal Lean build. Leaves the sources alone."""
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
RUN = ROOT / "physics" / "run.py"


def missing_mode():
    r = runpy.run_path(str(RUN))
    np = r["np"]
    c = r["trial"](111).get(0, 1)
    L, Y = np.linalg.eigh(c.panel(np.arange(c.n)))
    order = np.argsort(-abs(L))
    idx = order[abs(L[order]) > 0.014]
    count = r["count"]
    count(c, Y[:, idx], L[idx], 0.014, 0)
    try:
        count(c, Y[:, idx[1:]], L[idx[1:]], 0.014, 0)
    except (AssertionError, np.linalg.LinAlgError) as exc:
        if isinstance(exc, np.linalg.LinAlgError) and "positive definite" not in str(exc):
            raise
        print("PASS: the spectral count rejected the omitted dominant mode.")
    else:
        raise RuntimeError("The incomplete spectral list was accepted.")


def damaged_entry():
    # Use the exact witnesses but force the first widened purity to be one.
    src = (LEAN / "Haldane/Certificates/Case1.lean").read_text(encoding="utf-8")
    src = src.split("set_option maxHeartbeats")[0] + "end Haldane.Cert.Case1\n"
    bad, k = re.subn(r"(def start : Point := ⟨444, )\d+,", r"\g<1>10000000000,", src)
    if k != 1:
        raise RuntimeError("The first widened rectangle has changed.")
    for sample, should_pass in [(src, True), (bad, False)]:
        check = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"],
                               cwd=LEAN, input=sample, capture_output=True, encoding="utf-8")
        if should_pass != (check.returncode == 0):
            raise RuntimeError(check.stdout + check.stderr)
        if not should_pass and ("false" not in check.stdout or "decide" not in check.stdout):
            raise RuntimeError("Unexpected rejection: " + check.stdout + check.stderr)
    print("PASS: the kernel accepted the original entry and rejected the inflated purity.")


if __name__ == "__main__":
    result = subprocess.run([sys.executable, "-IBO", str(RUN)], capture_output=True)
    if result.returncode == 0 or b"enable assertions" not in result.stderr:
        raise RuntimeError("The assertion-disabled invocation was not rejected.")
    print("PASS: disabled assertions were rejected.")
    missing_mode()
    damaged_entry()
