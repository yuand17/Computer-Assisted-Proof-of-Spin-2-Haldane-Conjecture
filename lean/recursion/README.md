# From four inequalities to a uniform gap

This self-contained Lean 4.26.0 project proves the finite iteration and the continuation to every larger even ring. It works with lists of energies and spatial weights. The [main Lean development](../README.md) uses a concrete spin Hamiltonian and a different interface.

The theorem [Haldane.SpinTwo.gap_from_four_bounds](Haldane.lean) assumes $J>0$, the two conditions [PhysicalOrder and SpaceTrace](Haldane/SpinTwo.lean) and the [four finite estimates](../../proof/README.md) with weak inequalities. It concludes

$$
\frac{J}{6200}<\inf_{\substack{n\ge4\\ n\ \mathrm{even}}}(E_1(n)-E_0(n)).
$$

The physical ordering includes a gap of at least $2J/n$ and three copies of the first excited energy. The spatial assumption supplies a power sum representation with a bound on the largest remaining weight. The thermal representation follows from the finite sum. The matrix estimates and the physical realizations of these hypotheses lie outside this project.

## How the proof works

1. [Pressure](Haldane/Pressure.lean) and [StartBounds](Haldane/StartBounds.lean) reduce the inputs to three possible starts at 312, 624 or 1248 sites.
2. [Integer tests](Haldane/IntegerTests.lean) check the [three tables](Haldane/Certificates/) using `decide +kernel`. [Roots](Haldane/Roots.lean) and [Factors](Haldane/Factors.lean) turn the tests into real inequalities. The [Python generator](tools/generate.py) proposes table entries and is unnecessary for checking them.
3. [Links](Haldane/Links.lean) covers the intervening lengths. [Tail](Haldane/Tail.lean) preserves the ratio $\Phi(q)/B$ when the width increases by two and inverse temperature $B$ increases proportionally. The [invariant](../../proof/invariant.md) here uses $\Phi(q)=\log(3/q)-1.001-q^{3/4}/2$.
4. [Uniform](Haldane/Uniform.lean) combines the finite prefix with a common lower bound on the infinite tail. [Analytic](Haldane/Analytic.lean) exposes the tail argument separately.

## Rebuild

From this directory, use Git and elan. The [toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json) are pinned. Clear any toolchain override left by the separate Lean 4.36.0 build.

```bash
unset ELAN_TOOLCHAIN LEAN_PATH
lake exe cache get Mathlib.Analysis.Convex.SpecificFunctions.Basic Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Tactic.FieldSimp Mathlib.Tactic.FunProp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake --wfail build
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the three statements and their axiom dependencies. Compare the output with the [recorded build](evidence/lean-build.log). To verify the recorded sources and configuration files, run `sha256sum -c evidence/sources.sha256` from this directory.
