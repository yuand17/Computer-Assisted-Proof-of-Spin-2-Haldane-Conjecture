The periodic spin-two Haldane gap
Computational supplement for local verification, 12 December 2026
Source revision 9b4c248bb9790e31865eb2ad7372a352c33224f2

The files under research/ are unmodified Git blobs from this revision. The
directory identifiers are preserved because the programs resolve related
inputs by relative path. This separate package retains repository identifiers
and is intended for local review. It is not an anonymized submission file.

1. Quick checks

Unpack the archive. In Bash, start at the directory containing this file.
Use Python 3.11 or newer with assertions enabled. The following three checks
use the standard library only. No Git checkout, network or GPU is needed.

  sha256sum --check --quiet SHA256SUMS
  unset PYTHONOPTIMIZE PYTHONPATH
  BASE="$PWD/research/integer-spin"
  ROUND="$BASE/2026-12-12_yuand17_2236626c"
  AUDIT="$BASE/2026-12-12_yuand17_357536b6"
  REPLICA="$BASE/2026-12-12_LWKJJONAK_c858e61a"
  python -B "$ROUND/replay/verify.py"
  python -B "$AUDIT/independent_rate.py"
  python -B "$REPLICA/scripts/moments.py"

The first command using Python checks recorded matrix bounds, control logs,
the 62 endpoint signs through length 164, the subsequent long-ring signs and
the thermal bound. It performs two scalar iterations. The stronger iteration
gives the J/6200 lower bound for the full first gap on even rings from 4 on,
given the matrix enclosures and the analytic lemmas of the manuscript.

Write G_n = H_n/J + n K I with K = 4.76124821542906, x_n = min spec G_n
and F_n(t) = Tr exp(-t G_n). The second Python program takes as input

  F_224(8) <= 67.3,  x_224 >= -0.00132,  x_312 >= -0.000261,  x_2496 <= 0.

It independently checks the finite scalar steps. The three possible starting
lengths 312, 624 and 1248 yield terminal widths 15016, 15764 and 15940.
The extension to all larger even rings uses the analytic tail argument.
For a separate Rust implementation, run in a writable working directory

  rustc -O -C overflow-checks=yes "$REPLICA/check_rate.rs" -o check_rate
  ./check_rate

The third Python program checks the 92 rows of moments.tsv against the
replication logs. It must report the unresolved sign at 146 in the default
run, then 62 successful signs for each of A and B. A positive upper bound
leaves the true sign undecided. The two remedies share much of the data.
Expected outputs are in $REPLICA/logs, $AUDIT/logs/rate.log and
$ROUND/results/audit/logs/quickfinal.log. Timings and process IDs can vary.

2. Regenerating the matrix bounds on Linux

The checks above read finite measurements or assume the four inequalities.
To reconstruct the finite measurements from the 71 required input files,
use a fresh working directory. The original reproduction used Python 3.12.7,
NumPy 1.26.4, SciPy 1.13.1, psutil 5.9.0 and g++ 14.2. Budget about 8 GiB per
large job and set --jobs to match available memory and CPU capacity. The
example uses two jobs. The recorded 16-job run took about half an hour.
The --simd option and remedy B require AVX-512F. Omit --simd on other CPUs.

  set -eu -o pipefail
  umask 077
  WORK=$(mktemp -d)
  ID=$(basename "$ROUND")
  EXTRA="$REPLICA/scripts"
  R="$WORK/regen/$ID"
  export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
  export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONNOUSERSITE=1
  cd "$ROUND"
  python -B replay/rebuild.py --list > "$WORK/inputs.txt"
  wc -l "$WORK/inputs.txt"
  python -B -u replay/rebuild.py --out "$WORK/regen" --jobs 2 --simd

A successful rebuild ends with the ordinary J/6890 comparison. Verify the
fresh seed, 57 physical blocks, auxiliary traces, endpoint signs and limiting
slope against the stated bounds before using the separate sharper program

  python -B "$ROUND/workers/powers2/fresh.py" 6200

Solver proposals depend on the numerical environment. If generation fails,
inspect the exit status and logs in "$WORK/regen/logs". The two paths below
apply specifically to an unresolved 146-site sign after successful generation
and self-tests and assembly of the long-ring data. Do not propagate a failed
sign, mix intervals between runs or use a failed generation job as input.

A. Keep all 37 new blocks. Verify the tighter insertion bounds and use them
for the endpoint tests. Check seed.log, eight.log and aux.log separately
against the manuscript. The downstream programs use fixed thresholds.

  cd "$ROUND"
  python -B workers/review/cp988.py
  python -B "$EXTRA/check_angles.py"
  python -B workers/relay2/endpoint.py --short "$WORK/regen/logs/short.log" \
    --records "$R/workers/relay2/records" --terminal 164 --cone
  cd "$R"
  export USE_SIGNED_SIMD=1    # Set to 0 for a run without --simd.
  python -B replay/build_step.py signs
  python -B workers/pressure2/one_sign.py
  python -B replay/build_step.py propagate

B. Keep the original insertion bounds. Use a second copy for better proposed
columns in two sectors and remeasure both by signed integer arithmetic. This
path assumes the accelerated generation run, including its intdot self-test.

  mkdir "$WORK/second" "$WORK/kernel"
  cp -R "$BASE/." "$WORK/second/"
  SECOND="$WORK/second/$ID"
  cd "$SECOND"
  mkdir -p scratch/relay
  export TMPDIR="$WORK/kernel"
  g++ -O3 -std=c++17 -fPIC -shared -mavx512f replay/intdot.cpp -o "$TMPDIR/intdot.so"
  python -B replay/intdot.py test
  for s in 0 1
  do
    e=$((1-2*s))
    python -B "$EXTRA/refine.py" "$s" "$e"
    python -B replay/intdot.py relay --low "$s" --high "$s" \
      --parity "$e" --tag refined --seconds 3600
  done
  cd "$ROUND"
  python -B "$EXTRA/collect_again.py" "$WORK/regen" \
    "$SECOND/workers/relay2/refined" "$WORK/retest"

The collector verifies 36 generation and self-test logs and combines the 35
unchanged blocks with the two new measurements. After a successful remedy,
check the physical inputs and run the sharper program as above. Keep the
new generation logs and manifest with any results you report. This archive
omits temporary arrays, precompiled binaries and earlier exploratory runs.
SHA256SUMS covers all archive members except the manifest itself.
