"""Recompute the three analytical inputs, then check their Lean implication."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def finite():
    source = ROOT / "physics" / "run.py"
    run = subprocess.run([sys.executable, "-IB", str(source), "--inputs-only"],
                         text=True, stdout=subprocess.PIPE, check=True)
    cert = json.loads(run.stdout)
    heat = cert["heat"]
    if not (Fraction(cert["K"]) == Fraction("4.761248216")
            and heat["n"] == 296 and Fraction(heat["t"]) == Fraction(23, 4)
            and Fraction(heat["upper"]) == 4800
            and Fraction(cert["lo296"]) == Fraction(-1, 4440)
            and Fraction(cert["hi4736"]) == 0):
        raise ValueError("Numerical output does not match the three-input statement.")
    print("Numerical inputs match the shift, lengths, temperature and thresholds.")
    print(json.dumps(cert, sort_keys=True), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache", action="store_true", help="prepare the Mathlib cache first")
    ap.add_argument("--fresh", action="store_true", help="also replay all imported constants")
    ap.add_argument("--independent", action="store_true",
                    help="also check the exported declarations with Lean and Nanoda")
    args = ap.parse_args()
    subprocess.run([sys.executable, "-IB", str(ROOT / "package.py")], check=True)
    finite()
    flags = [flag for flag in ("--cache", "--fresh") if getattr(args, flag[2:])]
    subprocess.run(["bash", "verify.sh", *flags], cwd=ROOT / "lean", check=True)
    if args.independent:
        subprocess.run(["bash", "tools/verify-nanoda.sh"], cwd=ROOT / "lean", check=True)
    print("PASS: three external numerical checks and the Lean implication.")


if __name__ == "__main__":
    main()
