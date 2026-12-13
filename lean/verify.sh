#!/usr/bin/env bash
# Check the concrete periodic theorem in Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
manifest=SHA256SUMS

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
fresh=no
cache=no
for flag in "$@"; do
  case "$flag" in
    --cache) cache=yes ;;
    --fresh) fresh=yes ;;
    *) echo 'Usage: bash verify.sh [--cache] [--fresh]' >&2; exit 2 ;;
  esac
done
if ! theorems=$(awk '$1 == "#print" && $2 == "axioms" {print $3}' Check.lean) || [[ -z $theorems ]]; then
  echo 'Failed to list axiom checks from Check.lean.' >&2
  exit 1
fi
if [[ $cache == yes ]]; then
  modules=()
  while IFS= read -r module; do
    modules+=("$module")
  done < <(awk '$2 ~ /\.lean$/ {print $2}' "$manifest" |
    xargs awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' | LC_ALL=C sort -u)
  lake exe cache get "${modules[@]}"
fi

lean --version
lake --wfail build
if ! report=$(lake env lean --trust=0 -DwarningAsError=true Check.lean); then
  printf '%s\n' "$report" >&2
  exit 1
fi
printf '%s\n' "$report"
while IFS= read -r theorem; do
  expected="'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! grep -Fxq "$expected" <<< "$report"; then
    echo "Unexpected axiom report for $theorem" >&2
    exit 1
  fi
done <<< "$theorems"
echo 'Build, concrete statements and axiom checks passed.'
if [[ $fresh == yes ]]; then
  lake env leanchecker --fresh -v SpinTwoRing
  echo 'Fresh kernel replay of the project and its imports passed.'
fi
