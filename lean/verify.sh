#!/usr/bin/env bash
# Check the concrete periodic theorem in Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
manifest=evidence/periodic-gap/sources.sha256

if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c --quiet "$manifest"
elif command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c --quiet "$manifest"
else
  echo 'Install sha256sum or shasum to check the source manifest.' >&2
  exit 1
fi
echo 'Source hashes match.'

# Optional on a new machine. Only fetch dependencies of the imported mathlib files.
if [[ "${1:-}" == --cache ]]; then
  modules=()
  while IFS= read -r module; do
    modules+=("$module")
  done < <(awk '$2 ~ /\.lean$/ {print $2}' "$manifest" |
    xargs awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' | LC_ALL=C sort -u)
  lake exe cache get "${modules[@]}"
elif [[ $# -ne 0 ]]; then
  echo 'Usage: bash verify.sh [--cache]' >&2
  exit 2
fi

lean --version
lake --wfail build
if ! report=$(lake env lean --trust=0 -DwarningAsError=true Check.lean); then
  printf '%s\n' "$report" >&2
  exit 1
fi
printf '%s\n' "$report"
for theorem in SpinTwoRing.periodic_gap Haldane.Model.periodic_gap Haldane.Model.uniform_full_gap \
  Haldane.Model.physical_order Haldane.Model.spatial_spectrum Haldane.Model.space_trace; do
  expected="'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! grep -Fxq "$expected" <<< "$report"; then
    echo "Unexpected axiom report for $theorem" >&2
    exit 1
  fi
done
lake env leanchecker --fresh -v SpinTwoRing
echo 'The four-input periodic gap theorem passed the axiom checks and fresh kernel replay.'
