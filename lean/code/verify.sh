#!/usr/bin/env bash
# Run in the code directory on a research server with Lean 4.36.0 and Mathlib.
# MATHLIB_DIR names a prebuilt v4.36.0 checkout. LEAN_PATH may be provided instead.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
ulimit -c 0
ulimit -s 65536
export LEAN_NUM_THREADS=3
export RAYON_NUM_THREADS=3
if [[ -n "${MATHLIB_DIR:-}" ]]; then
    mathlib=$(cd "$MATHLIB_DIR" && pwd)
    [[ $(git -C "$mathlib" rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
    LEAN_PATH=$(cd "$mathlib" && unset LEAN_PATH && lake env printenv LEAN_PATH)
fi
: "${LEAN_PATH:?Provide MATHLIB_DIR or LEAN_PATH}"
if [[ $(lean --version) != *'4.36.0,'* ]]; then
    echo 'Expected Lean 4.36.0' >&2
    exit 1
fi
lean --version
modules=(SpinTwo SpinGate SpinRows SpinPrelude SpinTables SpinEnclosure SpinRayleigh SpinReflection SpinLog SpinRelay SpinGram SpinCrossing SpinStability SpinLong SpinOrdering SpinTransfer SpinInvariant SpinPressure SpinPhysical SpinRotation SpinSchedule SpinHamiltonian SpinBridge SpinResult SpinThermal SpinPurityResult SpinPower SpinSpatialLimit)
work=$(mktemp -d "${VERIFY_PARENT:-$HOME/research}/spin2-check.XXXXXXXX")
for m in "${modules[@]}" Audit; do
    cp "$m.lean" "$work/"
done
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
build() {
    local m="$1"
    lean -j2 --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || {
        tail -n 30 "$m.log" >&2
        return 1
    }
    if grep -Eq 'sorryAx|native_decide\.ax|^.*: error:' "$m.log"; then
        cat "$m.log" >&2
        return 1
    fi
}
batch() {
    local m pid failed=0
    local -a jobs=()
    for m in "$@"; do
        build "$m" &
        jobs+=("$!")
    done
    for pid in "${jobs[@]}"; do
        wait "$pid" || failed=1
    done
    [[ "$failed" == 0 ]] || return 1
    for m in "$@"; do
        printf 'PASS %s\n' "$m"
    done
}
batch SpinTwo SpinGate SpinRows
batch SpinPrelude SpinTables
batch SpinEnclosure SpinRayleigh SpinReflection SpinLog
batch SpinRelay SpinGram SpinCrossing SpinStability
batch SpinLong SpinOrdering SpinTransfer SpinInvariant
batch SpinPressure SpinPhysical SpinRotation SpinSchedule
batch SpinHamiltonian
batch SpinBridge
batch SpinResult
batch SpinThermal
batch SpinPurityResult
batch SpinPower
batch SpinSpatialLimit
# The inventory contains only #print commands, no additional theorems.
lean -j2 --trust=0 -DwarningAsError=true Audit.lean > Audit.log 2>&1 || {
    cat Audit.log >&2
    exit 1
}
cat Audit.log
[[ $(grep -c "^#print axioms " Audit.lean) == 120 ]]
[[ $(wc -l < Audit.log) == 120 ]]
if grep -Ev "^'SpinTwo[.][^']+' (does not depend on any axioms|depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\])$" Audit.log; then
    echo 'Unexpected axiom report' >&2
    exit 1
fi
echo 'Axiom inventory passed.'
printf 'Replaying all %s project modules over their imports.\n' "${#modules[@]}"
# Isolate replays so that the checker never shares imported state across targets.
export LEAN_NUM_THREADS=1
replay_one() {
    local m="$1" status=0
    leanchecker --verbose "$m" > "$m.replay" 2>&1 || status=$?
    if [[ "$status" != 0 ]]; then
        cat "$m.replay" >&2
        echo "REJECT $m (process exit $status)" >&2
        return "$status"
    fi
    echo "REPLAY $m"
}
failed=0
for ((i=0; i<${#modules[@]}; i+=4)); do
    pids=()
    for m in "${modules[@]:i:4}"; do
        replay_one "$m" &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
done
[[ "$failed" == 0 ]] || exit 1
echo 'Project replay passed.'
# Fresh kernel replay of the finite data certificate includes Init and SpinRows.
LEAN_PATH="$PWD" leanchecker --fresh --verbose SpinTables
echo 'Fresh certificate replay passed.'
