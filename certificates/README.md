# Recompute the four numerical certificates

[Full checker](full_check.py) · [How the bounds are certified](METHODS.md) · [Energy intervals](records/endpoints.json) · [Thermal bounds](records/thermal-trace.log) · [Lean theorem](../lean/SpinTwoRing.lean#L87-L105)

This directory is self-contained. It includes the seven parameter files, all 83 sets of trial columns, the integer witness for the energy upper bound and the code that checks them. The calculation runs offline once its dependencies are installed.

## Run the complete calculation

Use 64-bit x86 Linux, Python 3.11 or later, NumPy, SciPy, Bash, GNU time, a C++20 compiler with OpenMP, and LP64 BLAS and LAPACK libraries. The build invokes `g++`. On Debian or Ubuntu, the system packages include `g++`, `libblas-dev`, `liblapack-dev`, `time` and `python3-venv`. A fast BLAS implementation helps. There is no GPU requirement.

From the **repository root**, with Python 3.11 available, the following example selects the same Python package versions used for the recorded run. It places the environment and results in a fresh directory.

~~~sh
set -eu
work=$(mktemp -d)
echo "Work directory: $work"
python3.11 -m venv "$work/venv"
py="$work/venv/bin/python"
"$py" -m pip install numpy==1.24.3 scipy==1.11.1
"$py" -B certificates/full_check.py "$work/results" --jobs 6
test -f "$work/results/OK"
cat "$work/results/energy.log"
cat "$work/results/thermal-trace.log"
~~~

If the dependencies are already installed, the calculation itself is one command. Choose an output directory that does not yet exist.

~~~sh
python3 -B certificates/full_check.py results --jobs 24
~~~

The default is six CPU threads. With three threads or more the driver runs the ordinary transfer checks, the thermal calculation and the remaining energy checks in parallel. With fewer threads it runs the three groups in sequence. The largest dense block has dimension 16,623. Allow at least 12 GiB of available RAM for a serial run or around 32 GiB for 24 threads, and 2 GiB of free disk space. The reference run took 19 min 19 s on a Xeon Gold 6148 using 24 threads, with about 12.8 GiB peak sampled aggregate resident memory. Runtime depends on the processor and BLAS implementation.

The driver uses MKL when it finds the runtime in the Python environment. Pass `--system-lapack` to link against the system LP64 LAPACK and BLAS. Use `--regenerate-upper` to generate a new stationary witness as well as certifying it. Leave Python assertions enabled.

## What success looks like

The final numerical message is

~~~text
PASS four finite inequalities: F224(8) < 67.3; x224 > -0.00132; x312 > -0.000261; x2496 < 0.
~~~

The process should exit with status zero and write `OK` in the chosen output directory. Each stage also writes a log and a JSON status file with the command, elapsed time, exit code and log digest. If a stage fails, read its log and use a new output directory for the next attempt.

| Output | What to inspect | Recorded example |
| --- | --- | --- |
| `thermal-trace.log` | All five twists and all auxiliary traces, ending with a bound below 67.3 | [Heat trace](records/thermal-trace.log) |
| `thermal-invariants.log` | Matrix hashes, traces and squared traces in the original magnetic basis | [Matrix comparisons](records/thermal-invariants.log) |
| `seed.log` and `short.json` | Ten-site row bound and the direct short-ring moments | [Seed](records/seed.log) · [Moments](records/short.json) |
| `local-norms.log` | Positive-map certificates for the ordinary and inserted transfers | [Norm tests](records/local-norms.log) |
| `energy.log` | Two strictly positive margins at each of 33 ring lengths and the 2496-site Rayleigh quotient | [Energy checks](records/energy.log) |
| `endpoints.json` | Outward-rounded moment intervals, root coefficients and endpoint margins | [Full record](records/endpoints.json) |
| `stationary.log` | A second route to the upper sign at length 2496 | [Integer witness check](records/stationary.log) |

A positive margin in the energy log means that the upper bound on the quadratic form is negative. The recorded checks give outgoing margins of 20093 and 23113 in units of $10^{-12}$ at lengths 224 and 312. The [reference calculation](../verification/README.md) uses a different enclosure. Both establish the same energy inequalities.

## Inspect individual certificates

Run the following from the repository root. Both commands use just the Python standard library.

~~~sh
python3 -B certificates/Heat/verify.py certificates/records/thermal.tar.gz
python3 -IBS certificates/Upper/check_upper.py \
  certificates/inputs/2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json \
  certificates/witness.json.gz
~~~

The first command sums the [1,313 saved block records](records/thermal.tar.gz) with directed rounding. The second checks 44 positive matrices by testing 884 leading principal minors with integer arithmetic. The [transfer archive](records/transfer.tar.gz) contains the 37 intermediate sets, both ordinary-block summaries and 38 sets of exterior-root pairings.

To check the integrity of the code and inputs, and then the separate output records, run

~~~sh
(cd certificates && sha256sum -c --quiet SHA256SUMS)
(cd certificates/records && sha256sum -c --quiet SHA256SUMS)
~~~

## Why the proposed vectors are enough

The solver proposes vectors, eigenvalue centers and a gauge. The checker rebuilds the operators and verifies the residuals of those proposals. It also proves bounds on the discarded subspaces. This second step is what lets the heat calculation count every low level and the energy calculation bound the entire remainder of a transfer trace.

The [technical note](METHODS.md) works through the estimates and rounding. The [original supplement](../verification/README.txt) describes how to generate another set of proposals from the trial tensors.
