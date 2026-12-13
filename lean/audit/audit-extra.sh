#!/usr/bin/env bash
# Invoke from a built project with this script's path. Keep the audit outside the checkout.
set -euo pipefail
umask 077
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
export LEAN_NUM_THREADS=3 RAYON_NUM_THREADS=3
scratch=$(mktemp -d "${TMPDIR:-/tmp}/audit-extra.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export EXTRA_PATH="$scratch"
checker=$(lake env sh -c 'command -v nanoda_bin')
echo "PID=$$"; hostname; pwd; date -u
echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS RAYON_NUM_THREADS=$RAYON_NUM_THREADS"
sha256sum -c --quiet evidence/periodic-gap/sources.sha256
sha256sum "$here/IndependentAudit.lean" "$here/check_deps.py"
cp "$here/IndependentAudit.lean" "$scratch/"
/usr/bin/time -v lake env lean --trust=0 -DwarningAsError=true -R "$scratch" \
    -o "$scratch/IndependentAudit.olean" "$scratch/IndependentAudit.lean"
names=(IndependentAudit.ring_entry IndependentAudit.rank_count IndependentAudit.partition_eq
       IndependentAudit.fixed_floor IndependentAudit.density_mono IndependentAudit.relay
       IndependentAudit.upper IndependentAudit.last_two_steps)
for pass in before with; do
  echo "Export pass: $pass"
  if [ "$pass" = with ]; then names+=(IndependentAudit.audit); fi
  /usr/bin/time -v lake env bash -c \
    'export LEAN_PATH="$EXTRA_PATH:$LEAN_PATH"; exec leanexport IndependentAudit -- "$@"' \
    run "${names[@]}" >"$scratch/spin2.ndjson"
  (
    cd "$scratch"
    wc -lc spin2.ndjson; sha256sum spin2.ndjson
    python3 -B "$here/check_deps.py" spin2.ndjson "${names[@]}"
    python3 -B - "${names[@]}" <<'PY'
import sys,json
conf={"export_file_path":"spin2.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],
      "unpermitted_axiom_hard_error":True,"nat_extension":True,"string_extension":True,
      "pp_declars":sys.argv[1:],"pp_options":{"proofs":False,"width":100},
      "pp_to_stdout":True,"print_success_message":True}
json.dump(conf,open("check.json","w"))
PY
    /usr/bin/time -v "$checker" check.json | tee report.log
    grep -Fq 'declarations with no errors' report.log
    for t in "${names[@]}"; do grep -Fq "theorem $t " report.log; done
  )
done
date -u; echo 'Independent audit completed.'
