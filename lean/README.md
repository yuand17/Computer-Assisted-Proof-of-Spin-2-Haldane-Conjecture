# The periodic spin-two gap from three finite bounds

[SpinTwoRing.lean](SpinTwoRing.lean) starts with the five magnetic states, the spin matrices, and the sum over all nearest-neighbour bonds including the closing bond. The public theorem is `SpinTwoRing.periodic_gap`. Write $E_i(N;J)$ for the eigenvalues of that matrix, in increasing order with multiplicity starting at zero. Put $h_N=H_N(1)$, $K=4.761248216$ exactly, $x_N=E_0(N;1)+NK$ and $F_N(t)=\operatorname{Tr}\exp[-t(h_N+NKI)]$. The external inputs are

$$
F_{296}(23/4)\le4800,\qquad
-1/4440\le x_{296},\qquad x_{4736}\le0 .
$$

For every $J>0$ the conclusion is

$$
\frac{J}{120000}<
\inf_{\substack{N\ge4\\N\ {\rm even}}}\big(E_1(N;J)-E_0(N;J)\big).
$$

`SpinTwoRing.uniform_even` produces one common lower bound strictly above that threshold. `SpinTwoRing.even_liminf` proves the same strict lower bound for the liminf along $N=2k+4$, with upper bound $2J$. `SpinTwoRing.size_bounds` proves the latter upper bound for each ring with no numerical inputs. None of these statements assumes convergence or refers to an infinite-volume state. The separate numerical verifier supplies the three finite inequalities. Its sharper variational upper endpoint is outside this Lean project.

## Reproduce

Use the version in [lean-toolchain](lean-toolchain) and the revisions in [lake-manifest.json](lake-manifest.json). From a fresh checkout or an extracted source ZIP, run in the directory containing [lakefile.toml](lakefile.toml).

~~~sh
lake exe cache get $(awk '$2 ~ /\.lean$/ {print $2}' SHA256SUMS | xargs awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' | sort -u)
lake --wfail build
lake env lean --trust=0 -DwarningAsError=true Check.lean
~~~

The cache command is only for initial dependency setup. The build uses Lean's kernel to check the proofs. [Check.lean](Check.lean) checks the Hamiltonian and normalization separately and prints the theorem types and axioms. Expect `propext`, `Classical.choice` and `Quot.sound`. The following optional, slower replay starts from an empty kernel environment, including the imported libraries.

~~~sh
lake env leanchecker --fresh -v SpinTwoRing
~~~

## Reading order

1. [Spin](Haldane/Model/Spin.lean), [SpinZ](Haldane/Model/SpinZ.lean) and [Levels](Haldane/Model/Levels.lean) identify the exact physical model, the unitary basis change, the eigenvalue order and the $J$ scaling.
2. [MinorComplete](Haldane/Model/MinorComplete.lean), [SpinField](Haldane/Model/SpinField.lean) and [SpinOrder](Haldane/Model/SpinOrder.lean) establish the fixed-length bound $2/N$ in exchange units and the three copies of the first excitation. [SpaceTrace](Haldane/Model/SpaceTrace.lean) uses the turned checkerboard, spatial rank comparison and a common subsequence to obtain the spatial powers for all even lengths.
3. [Pressure](Haldane/Pressure.lean) splits on four successive energies. [StartBounds](Haldane/StartBounds.lean) proves the required exponential estimates. [Finite](Haldane/Finite.lean) uses [integer witnesses](Haldane/Certificates/) checked by `decide +kernel`. Each comparison uses the actual ratio of successive widths, reduced in [Roots](Haldane/Roots.lean). Python is unnecessary for this check.
4. [Tail](Haldane/Tail.lean) doubles both axes indefinitely. [Uniform](Haldane/Uniform.lean) uses the fixed-ring estimate below the terminal width. [Haldane.lean](Haldane.lean) specializes the resulting implication to the spin-two Hamiltonian. The final identification with the magnetic basis is in [SpinTwoRing](SpinTwoRing.lean).
5. [Upper](Haldane/Model/Upper.lean) sums the variational tests obtained from the three local spins at every site. This separate argument bounds the liminf from above.

The project includes source files from [Sirui Lu's CertifiedGaps](https://github.com/LionSR/CertifiedGaps) and the earlier thermal-MPO gap project. See the [MIT notice](vendor/LICENSE-CertifiedGaps) and [Apache license](vendor/LICENSE-Apache-2.0). The physical argument follows [The periodic spin-two Haldane gap](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/paper/spin2-en.tex) with a different shift, inputs, finite schedule and tail proof.
