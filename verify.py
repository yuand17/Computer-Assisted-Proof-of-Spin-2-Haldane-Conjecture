"""Run the three checks in Appendix B on the archived matrix enclosures."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SUPPLEMENT = ROOT / "verification"
BASE = SUPPLEMENT / "research" / "integer-spin"
PRIMARY = BASE / "2026-12-12_yuand17_2236626c"
AUDIT = BASE / "2026-12-12_yuand17_357536b6"
REPLICA = BASE / "2026-12-12_LWKJJONAK_c858e61a"


def check_files():
    lines = (SUPPLEMENT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    seen = set()
    for line in lines:
        expected, name = line.split("  ", 1)
        path = (SUPPLEMENT / name).resolve()
        if not path.is_relative_to(SUPPLEMENT) or path in seen:
            raise SystemExit(f"Invalid manifest entry: {name}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        seen.add(path)
    if len(seen) != 199:
        raise SystemExit("Incomplete supplement manifest")
    print(f"Verified SHA-256 for {len(seen)} files.", flush=True)


def main():
    if sys.version_info < (3, 11) or not __debug__:
        raise SystemExit("Use Python 3.11 or later with assertions enabled.")
    check_files()
    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    env.pop("PYTHONOPTIMIZE", None)
    env.update(PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    checks = [
        ("Recorded enclosures and gap bounds", PRIMARY / "replay/verify.py"),
        ("Independent calculation from the four estimates", AUDIT / "independent_rate.py"),
        ("146-site control and both successful runs", REPLICA / "scripts/moments.py"),
    ]
    for index, (label, script) in enumerate(checks, start=1):
        print(f"\n[{index}/{len(checks)}] {label}", flush=True)
        subprocess.run([sys.executable, "-B", str(script)], cwd=SUPPLEMENT, env=env, check=True)
    print("\nAll three checks passed using the recorded matrix enclosures.")


if __name__ == "__main__":
    main()
