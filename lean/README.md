# Lean verification of the periodic gap argument

[Top-level theorem](code/SpinSpatialLimit.lean) · [Hamiltonian](code/SpinHamiltonian.lean) · [Build and replay log](results/LeanBuild.log) · [Axiom reports](results/LeanAxioms.log)

Weikang Li's Lean 4.36.0 development defines the spin-2 Hamiltonian on the full space of $5^N$ configurations. The theorem `SpinTwo.Chain.periodic_from_spatial_limits` at the end of [SpinSpatialLimit.lean](code/SpinSpatialLimit.lean) proves a conditional statement. Given the five inputs below, there exists one $c>1/6200$ such that every even ring of length $N\ge4$ has a unique ground state and

$$
E_1(N)-E_0(N)\ge cJ.
$$

The code normalizes energies by $J$. The quantifier on $c$ comes before the one on $N$. The conclusion therefore bounds the infimum strictly, even if the sequence of gaps has no limit.

## What the theorem takes as input

| Argument | What remains to be supplied for this Hamiltonian | Relevant derivation |
|---|---|---|
| [SectorData](code/SpinBridge.lean) | Connect the sector ordering, multiplets and reflection estimates to the physical spectrum. | [Ordering](../proof/ordering.md) |
| [SpatialMomentLimits](code/SpinSpatialLimit.lean) | Construct spatial spectra common to all even lengths at fixed temperature, with the required multiplicities and trace limits. | [Spatial transfer](../proof/spatial.md) |
| [Measurements](code/SpinResult.lean) | Establish the trial moment enclosures, initial energy, trace estimates and limiting energy for the actual matrices. | [Finite estimates](../proof/README.md) |
| [FinitePurities](code/SpinPurityResult.lean) | Establish the purity bounds at intermediate lengths and at the ends of the three finite runs. | [Finite iteration](../proof/rate.md) |
| [synchronized](code/SpinSpatialLimit.lean) | Control both purities when the width and inverse temperature increase together. | [Two directions](../proof/propagation.md) |

The [finite power inequalities](code/SpinPower.lean) and [limit argument](code/SpinSpatialLimit.lean) prove the one-sided change from $2w$ to $2w+2$ using the spatial hypothesis. The [thermal comparison](code/SpinThermal.lean) turns a purity bound into a gap. The [schedule](code/SpinSchedule.lean) carries the estimate through arbitrarily many steps.

The [separate recursion proof](recursion/README.md) verifies the finite iteration and the simultaneous change under its own spectral hypotheses. It uses a different representation and toolchain. Neither development imports the other. Section 8 of the [paper](../paper/spin2-en.pdf) treats infinite-volume states outside both Lean developments.

## Integer certificate

[SpinTables.lean](code/SpinTables.lean) embeds the [92 rows of measured intervals](../verification/research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/moments.tsv) and two integer margins per row. [SpinRows.lean](code/SpinRows.lean) chooses endpoints by coefficient sign and clears positive denominators. The kernel checks the resulting integers. Positive margins certify the required signs.

| Run | Rows | Outgoing margin at 146 | Outgoing margin at 164 |
|---|---:|---:|---:|
| Initial | 30 | −387931 | Not reached |
| A, tighter insertion bounds | 31 | 1410848 | 866486 |
| B, refined columns | 31 | 873765 | 331432 |

[SpinEnclosure.lean](code/SpinEnclosure.lean) explains the passage to real inequalities. [SpinRelay.lean](code/SpinRelay.lean) uses either successful set of enclosures. The accuracy of the original matrix measurements is an explicit input.

Three source comments refer to material by its original filename. The corresponding files are the [long-ring output](../verification/research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/logs/long.log), [Rust output](../verification/research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/logs/check_rate.log) and [tail invariant](../proof/invariant.md).

## Rebuild on Linux

Use Git, Bash and elan. Run the following from this directory with a fresh working location for Mathlib. For an existing checkout, set `MATHLIB_DIR` to its absolute path and verify the revision before running the script.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
elan toolchain install "$ELAN_TOOLCHAIN"
export VERIFY_PARENT="$(mktemp -d)"
export MATHLIB_DIR="$VERIFY_PARENT/mathlib4"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$MATHLIB_DIR"
(
  set -e
  cd "$MATHLIB_DIR"
  test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  lake exe cache get
)
bash code/verify.sh
```

The [script](code/verify.sh) checks the toolchain and Mathlib revision, then builds in a fresh subdirectory of `VERIFY_PARENT`. It leaves the build files there for inspection. Check for 28 `PASS` and 28 `REPLAY` lines, `Axiom inventory passed.` and `Fresh certificate replay passed.`

The archived run replayed each project module over its imports. The extra replay from an empty environment covers the integer certificate and its dependencies. Of the [120 declarations](code/Audit.lean), six use no axioms. The rest use subsets of `propext`, `Classical.choice` and `Quot.sound`. Theorem arguments are visible in the statements and do not appear in the axiom inventory.

The code and logs preserve the development at revision `dfeedb7df862d5cbc624a517f2b169c7ff6d1ee5`, which extends `223c9f94c403d8644336360714fa7e389cf8bca5` with the one-sided widening proof.
