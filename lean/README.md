# The periodic spin-two gap in Lean

Start with [SpinTwoRing.lean](SpinTwoRing.lean). Its first 43 lines define the spin matrices, every exchange bond, the periodic Hamiltonian, the ordered energies, the energy shift and the heat trace. The [last theorem](SpinTwoRing.lean#L87-L105) states the result directly in those variables.

~~~lean
theorem periodic_gap {J : ℝ} (hJ : 0 < J)
    (heat : F 224 8 ≤ 67.3)
    (lo224 : -0.00132 ≤ x 224)
    (lo312 : -0.000261 ≤ x 312)
    (hi2496 : x 2496 ≤ 0) :
    J/6200 < sInf ((fun n => E J n 1 - E J n 0) '' {n : ℕ | 4 ≤ n ∧ Even n})
~~~

The [numerical certificates](../certificates/README.md) establish these four inequalities with strict margins. Lean proves the complete analytic implication, including both spectral comparisons, the three finite schedules and the induction over all larger even lengths.

## Build and replay

Use Bash, Git, [elan](https://github.com/leanprover/elan) and either `sha256sum` or `shasum`. The [toolchain](lean-toolchain) selects Lean 4.36.0-rc1. The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies. From the repository root, run

~~~sh
bash lean/verify.sh --cache
~~~

The [script](verify.sh) verifies 176 hashes, retrieves the required mathlib cache, builds with warnings treated as errors, checks [Check.lean](Check.lean) at trust level zero, inspects the theorem declarations and then replays the imported environment from scratch. Once the dependencies are prepared, `bash lean/verify.sh` suffices. During the fresh replay several minutes can pass without output. A successful run ends with

~~~text
The four-input periodic gap theorem passed the axiom checks and fresh kernel replay.
~~~

For manual inspection, enter `lean/` and run the individual commands below after preparing the cache.

~~~sh
lake --wfail build
lake env lean --trust=0 -DwarningAsError=true Check.lean
lake env leanchecker --fresh -v SpinTwoRing
~~~

The [verification transcript](evidence/periodic-gap/run.log) contains the theorem signatures and all 17 axiom reports. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`. The check rebuilt 168 modules and took about 14 minutes on eight CPU threads with dependency archives cached.

## Follow the proof

### 1. From the physical Hamiltonian to the ordered spectrum

For each site, the basis runs from $m=-2$ to $m=2$. The exchange operator is

$$
S^z\otimes S^z+\tfrac12(S^+\otimes S^-+S^-\otimes S^+).
$$

The index `finRotate n` connects the final site to the first. Index zero denotes the ground energy and index one denotes the next entry, counting multiplicity. [Spin.lean](Haldane/Model/Spin.lean) proves the commutation relations and Casimir, [SpinZ.lean](Haldane/Model/SpinZ.lean) gives the unitary change to the magnetic basis, and [Levels.lean](Haldane/Model/Levels.lean) orders all $5^n$ eigenvalues and restores the factor $J$.

The proof needs two facts about the first excited level. Its energy exceeds the ground energy by at least $2J/n$, and it occurs at least three times. [MinorComplete.lean](Haldane/Model/MinorComplete.lean) relates neutral excitations to the lowest charged energy using stable polynomials and adjacent minors. [Field.lean](Haldane/Model/Field.lean) proves a lower bound of $2Jm^2/n$ in magnetization sector $m$. [SpinOrder.lean](Haldane/Model/SpinOrder.lean) combines these facts with the spin ladder operators.

### 2. From a checkerboard to one spatial spectrum

At each fixed $t>0$, the spatial representation gives one list of weights for all even lengths $n\ge4$,

$$
\operatorname{Tr}\exp(-tH_n/J)=\sum_{i=0}^{\infty}u_i(t)^n,
\qquad u_0\ge u_1=u_2=u_3\ge u_4\ge\cdots\ge0.
$$

[CheckerTrace.lean](Haldane/Model/CheckerTrace.lean) reads the finite checkerboard along the ring. [TurnProof.lean](Haldane/Model/TurnProof.lean) proves positivity and stability of the turned gate. Write $A,B$ for the two layers and $T=\sqrt A B\sqrt A$. The identity $\sqrt A\,T^r\sqrt A=(AB)^rA$ lets the proof use the spectrum on the left and stable symbols on the right.

[SpaceMinor.lean](Haldane/Model/SpaceMinor.lean) and [SpaceComparison.lean](Haldane/Model/SpaceComparison.lean) bound the non-leading neutral eigenvalues by the neighboring charged maxima. [Multiplet.lean](Haldane/Model/Multiplet.lean) constructs three independent vectors. If their eigenvalue ties for first place, [SpaceVectors.lean](Haldane/Model/SpaceVectors.lean) supplies a fourth. This explains why the equalities at ranks 1, 2 and 3 in [SpaceTransfer.lean](Haldane/Model/SpaceTransfer.lean) survive a tie.

[TimeLimit.lean](Haldane/Model/TimeLimit.lean) proves convergence of the Trotter traces. The second moment gives compactness in [SpatialLimit.lean](Haldane/Model/SpatialLimit.lean). A common subsequence preserves all even moments from order four and the three equal ranks. [SpaceTrace.lean](Haldane/Model/SpaceTrace.lean) incorporates the energy shift.

### 3. From four bounds to the strict infimum

[Haldane.lean](Haldane.lean) puts the two spectral results into `gap_from_four_bounds`. [Pressure.lean](Haldane/Pressure.lean) gives the exhaustive starting cases. [Finite.lean](Haldane/Finite.lean) and [Links.lean](Haldane/Links.lean) verify the [integer witnesses](Haldane/Certificates/) with `decide +kernel`. The Python [table generator](tools/generate.py) is optional.

| Starting length | Updates | Final width | Intervals needing a strict comparison |
| ---: | ---: | ---: | ---: |
| 312 | 353 | 15016 | 89 |
| 624 | 295 | 15764 | 94 |
| 1248 | 229 | 15940 | 95 |

[Interpolation.lean](Haldane/Interpolation.lean) fills the intervals between widths, including lengths $4k+2$. [Potential.lean](Haldane/Potential.lean) proves the monotonicity needed by [Tail.lean](Haldane/Tail.lean). The [invariant explained in the proof notes](../proof/invariant.md) yields a common tail bound above $J/6200$. [Uniform.lean](Haldane/Uniform.lean) combines it with the finite prefix. The equivalent `uniform_full_gap` theorem in [Haldane.lean](Haldane.lean#L75-L100) supplies one constant $c>J/6200$ separating a unique ground level from every other entry at every allowed length.

## Independent checks

These commands start at the repository root. The first needs the built Lean project. The next two need only Python 3.11+.

~~~sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true audit/IndependentAudit.lean)
python3 -B lean/audit/check_tables.py lean
python3 -B lean/audit/negative_tables.py lean
~~~

[IndependentAudit.lean](audit/IndependentAudit.lean) writes the matrix entries using $(i+1)\bmod n$ and the ladder formula. It checks how eigenvalue multiplicities and the shifted trace enter the theorem. It also derives the fixed-size gap and monotonicity of $x_n/n$ before the numerical inputs are used. Its `last_two_steps` proves the 224- and 312-site energy bounds from the 164-site bound and the moment estimates printed in the paper.

The [table check](evidence/periodic-gap/check_tables.log) made 9,940 integer power comparisons. The [negative controls](evidence/periodic-gap/negative_tables.log) show how four deliberately corrupted entries were rejected.

For a second type checker, use a Linux toolchain that includes `leanexport` and `nanoda_bin`. Run

~~~sh
bash lean/tools/verify-nanoda.sh
(cd lean && bash audit/audit-extra.sh)
~~~

The [first export](evidence/periodic-gap/run.log) passed Nanoda with 58,611 declarations. The [two additional exports](evidence/periodic-gap/audit-replay.log) check the prerequisite lemmas and then the complete physical statement. The first export of these lemmas omits the final gap theorem, checking the direction of the dependencies.

## Credits

The project includes components from [Sirui Lu's CertifiedGaps](https://github.com/LionSR/CertifiedGaps). The [upstream notices](vendor/LICENSE-CertifiedGaps) and [Apache 2.0 license](vendor/LICENSE-Apache-2.0) are included.
