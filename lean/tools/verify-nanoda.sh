#!/usr/bin/env bash
# Optional second checker. The primary proof build has no Nanoda dependency.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake --wfail build
checker=$(lake env sh -c 'command -v nanoda_bin') || {
  echo 'This optional check needs nanoda_bin from the Lean toolchain.' >&2
  exit 1
}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/spin2-export.XXXXXXXX")
trap 'rm -f -- "$tmp/spin2.ndjson" "$tmp/report.log"; rmdir -- "$tmp"' EXIT
lake env leanexport SpinTwoRing -- SpinTwoRing.periodic_gap SpinTwoRing.even_liminf SpinTwoRing.uniform_even Haldane.Model.periodic_gap \
  Haldane.Model.uniform_full_gap > "$tmp/spin2.ndjson"
lake env leanchecker --from-export "$tmp/spin2.ndjson"
(
  cd "$tmp"
  "$checker" "$root/tools/nanoda.json" | tee report.log
  for thm in SpinTwoRing.periodic_gap SpinTwoRing.even_liminf SpinTwoRing.uniform_even Haldane.Model.periodic_gap Haldane.Model.uniform_full_gap; do
    grep -Fq "theorem $thm :" report.log
  done
  grep -Fq 'declarations with no errors' report.log
)
echo 'External type check passed for all five declarations.'
