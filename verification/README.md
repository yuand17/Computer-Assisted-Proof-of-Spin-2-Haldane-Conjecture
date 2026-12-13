# Reproducing the finite checks

The [English manuscript](../paper/spin2-en.pdf) separates the matrix computations from the inequalities that use their outputs. This directory contains the extracted [computational supplement](../paper/spin2-verification.zip) cited in Appendix B. For an independent reconstruction of the four inequalities from trial data and candidate vectors, use the [CPU checker](../certificates/README.md).

## Check the recorded bounds

Run the following from the repository root with Python 3.11 or newer. Leave assertions enabled.

```sh
python -B verify.py
```

The [driver](../verify.py) verifies all 199 entries in the manifest, then runs the three checks below. It needs no network, GPU or third-party Python packages.

| Check | Inputs and expected result |
|---|---|
| [1. Replay the calculation](research/integer-spin/2026-12-12_yuand17_2236626c/replay/verify.py) | Reads the archived records. Checks 62 signs through length 164, long-ring energy tests and the trace estimate. Both $J/6890$ and the sharper $J/6200$ use the same four physical inputs. [Expected output](research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/quickfinal.log) |
| [2. Repeat the finite iteration](research/integer-spin/2026-12-12_yuand17_357536b6/independent_rate.py) | Starts directly from the four estimates. Uses integer square roots and binomial series to reach widths 15016, 15764 and 15940. [Expected output](research/integer-spin/2026-12-12_yuand17_357536b6/logs/rate.log) |
| [3. Recompute the signed margins](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/scripts/moments.py) | Reads [92 rows](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/moments.tsv) and compares both endpoints with the three runs below. [Expected output](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/logs/moments.log) |

### Why the third test prints “Default failure reproduced”

At length 146 the initial interval straddled zero at the outgoing endpoint. The bound could not be propagated. The check must recover that result before testing either remedy. A positive margin in the following table certifies a negative upper bound for the polynomial. The margin is the floor of $-10^{12}$ times that upper bound.

| Run | Change | At 146 | At 164 |
|---|---|---:|---:|
| [Initial](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/logs/medium_original.log) | Original bounds and columns | −387931 | Stopped |
| [A](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/logs/medium_cone.log) | Keep all 37 blocks and tighten the insertion bounds | 1410848 | 866486 |
| [B](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/logs/medium_refined.log) | Keep the original bounds and remeasure two blocks | 873765 | 331432 |

Both A and B must pass all 31 pairs of endpoint tests. They share 35 blocks and are evaluated separately. The [Lean proof](../lean/SpinTwoRing.lean) takes the resulting energy and trace bounds into the uniform-gap argument. A separate [Rust calculation](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/check_rate.rs) checks the finite iteration.

## Regenerate the matrices on Linux

The short tests use saved enclosures. For a fresh matrix calculation, read Section 2 of [README.txt](README.txt), including the environment, resource estimates and recovery steps. To list the 71 required input files without launching the calculation, run this command from the repository root.

```sh
python -B verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/rebuild.py --list
```

The inputs include the [auxiliary trial](research/integer-spin/2026-12-01_yuand17_ad16b1b8/workers/bootstrap/covariant137.json), [spin-tensor decoder](research/integer-spin/2026-12-01_yuand17_ad16b1b8/workers/variational/stationary_trial.py) and [long-ring trial](research/integer-spin/2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json). The programs locate these files by relative path. Keep the directory layout intact.

- Use a new output directory and allow about 8 GiB per large job. The archived Linux setup used Python 3.12.7, NumPy 1.26.4, SciPy 1.13.1, psutil 5.9.0 and g++ 14.2. Use `--simd` only with AVX-512F.
- Keep the work directory and inspect the status and logs if the calculation stops. With `set -e` in a script, preserve the exit status of the rebuild command using `|| status=$?`. Do not continue after a failed generation or self-test. The two remedies in the instructions apply specifically to an unresolved sign at 146.
- The [rebuild driver](research/integer-spin/2026-12-12_yuand17_2236626c/replay/rebuild.py) finishes with the $J/6890$ comparison. After checking the newly generated bounds against the [four required estimates](../proof/README.md), run the [sharper iteration](research/integer-spin/2026-12-12_yuand17_2236626c/workers/powers2/fresh.py) with argument `6200`. This script uses the stated thresholds. It does not read a new run's measurements automatically.

## Additional angular check

The repository also includes [small_moments.py](research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/small_moments.py) and [integer_ball.py](research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/integer_ball.py) from the same revision. These two extra modules support the optional comparison in [magnetic.py](research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/magnetic.py). They are outside the original ZIP and its manifest. The three Appendix B checks and the 71-file reconstruction do not require them.

## How the records fit together

The original names correspond to the three sets of data cited in the paper. [ROUND](research/integer-spin/2026-12-12_yuand17_2236626c/) holds the main computation, [REPLICA](research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/) contains the second run using shared matrix routines and [AUDIT](research/integer-spin/2026-12-12_yuand17_357536b6/) contains the independent scalar calculation.

The reference reconstruction checked 42 labels (41 nonempty blocks) and 38 exterior responses. The [independent calculation](../certificates/METHODS.md) uses a second implementation of the matrix measurements and verifies all 66 energy endpoints. See the [energy intervals](../certificates/records/endpoints.json) and [thermal-trace bounds](../certificates/records/thermal-trace.log).

At zero twist the three comparisons in [one_width.py](research/integer-spin/2026-12-12_yuand17_2236626c/workers/pressure2/one_width.py#L86-L93) exclude low levels from the higher magnetizations. The charge-one comparison $a_-+1/4>a_+$ has margin $0.249991744$. The independent checker also sums every magnetization directly.
