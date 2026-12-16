# Computer-Assisted Proof of the Spin-2 Haldane Conjecture

**Work done by Dong Yuan, Weikang Li, Si Jiang, Qi Ye**

Center for Quantum Information, Institute for Interdisciplinary Information Sciences, Tsinghua University

[Read the paper](paper/spin2-en.pdf) · [LaTeX source](paper/spin2-en.tex) · [Proof guide](proof/README.md) · [Lean proof](lean/README.md) · [Numerical certificates](certificates/README.md)

## The result

How much energy does it take to excite a very long chain of spin-2 atoms? On a ring of four sites, the answer is exactly $J$, the strength of the interaction. The challenge is to prove that the energy cost stays positive as the ring grows.

We prove that the spin-2 antiferromagnetic Heisenberg chain has a unique ground state on every even periodic ring of length $n\ge4$, with a **uniform lower bound on the full spectral gap**,

$$
\boxed{\displaystyle
\inf_{n\ge 4,\ n\ \mathrm{even}}
\bigl(E_1(n)-E_0(n)\bigr)>\frac{J}{6200}.}
$$

The Hamiltonian has only isotropic nearest-neighbor exchange,

$$
H_n=J\sum_{i=1}^n \mathbf S_i\cdot\mathbf S_{i+1},
\qquad J>0,\qquad \mathbf S_{n+1}=\mathbf S_1,\qquad
\mathbf S_i^2=6I.
$$

Here $E_0(n)$ and $E_1(n)$ are the two lowest eigenvalues of the full $5^n$-dimensional Hamiltonian, counted with multiplicity. The strict inequality holds **after taking the infimum**. Section 8 of the paper also proves uniqueness and purity of the infinite-chain ground state and a spectral gap of at least $J/6200$ for its ground-state Hamiltonian.

| Part of the proof | Where to start |
| --- | --- |
| **Mathematical argument** | The [paper](paper/spin2-en.pdf) explains how the finite calculations control infinitely many lengths. The [guide](proof/README.md) links each step to its derivation and code. |
| **Complete analytic proof in Lean** | [`SpinTwoRing.periodic_gap`](lean/SpinTwoRing.lean#L87-L105) starts with the explicit spin matrices, positive exchange and four finite inequalities. It proves the strict uniform bound, including the spectral comparisons and the induction over all even lengths. |
| **Numerical certificates** | A [CPU checker](certificates/full_check.py) verifies all four inequalities from trial data and proposed vectors. The [reference calculation](verification/README.md) provides a second implementation. Both passed every required comparison. |

**A note on the exposition**

The current natural-language manuscripts rely heavily on detailed, model-specific numerical certificates for finite systems. We are aware that these technical details can obscure the underlying physical intuition and make it difficult to see which aspects of the proof may generalize to other quantum many-body systems.

We are actively working to distill the essential ideas, simplify the argument, and develop a more transparent and physically intuitive presentation of the proof. We hope to share a revised exposition here as soon as possible.

In the meantime, the numerical certificates and the Lean proof have been independently checked, and the verification procedures are fully reproducible using the instructions below.

## Reproduce the result

Start from a fresh checkout. All commands in this section run from the repository root.

~~~sh
git clone --depth 1 https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture.git
cd Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture
git rev-parse HEAD
~~~

### 1. Check the saved measurements

With Python 3.11 or newer, run

~~~sh
python3 -B verify.py
~~~

This takes only the Python standard library. It verifies the 199 file hashes in the [computational supplement](paper/spin2-verification.zip), checks the energy and heat-trace bounds using recorded matrix enclosures, and repeats the finite iteration. The last test prints `Default failure reproduced` for a deliberately retained inconclusive comparison at 146 sites. It then checks [both successful refinements](verification/README.md). The final line should be

~~~text
All three checks passed using the recorded matrix enclosures.
~~~

### 2. Check the Lean proof

Install [elan](https://github.com/leanprover/elan) and make sure Git, Bash and a SHA-256 utility are available. Lean and mathlib are pinned in the project. The first run downloads the required dependencies.

~~~sh
bash lean/verify.sh --cache
~~~

The script verifies source hashes, builds the project, checks the public theorem statements and their axioms, then replays the imported environment from scratch with the Lean kernel. The last step can be silent for several minutes. Look for

~~~text
The four-input periodic gap theorem passed the axiom checks and fresh kernel replay.
~~~

The [recorded run](lean/evidence/periodic-gap/run.log) rebuilt 168 modules and completed in about 14 minutes with eight CPU threads and a prepared dependency cache. A second type checker, Nanoda, accepted 58,611 declarations. The [Lean guide](lean/README.md) includes the optional commands and an independent check of the Hamiltonian entries and eigenvalue multiplicities.

### 3. Recompute the numerical certificates

Use x86-64 Linux with Python 3.11+, NumPy, SciPy, Bash, GNU time, g++ with C++20 and OpenMP, and LP64 BLAS and LAPACK. The [setup guide](certificates/README.md) gives an environment matching the recorded run. The repository includes all trial data and candidate vectors. No GPU is required.

~~~sh
set -eu
work=$(mktemp -d)
echo "Results will be in $work/results"
python3 -B certificates/full_check.py "$work/results" --jobs 6
test -f "$work/results/OK"
cat "$work/results/energy.log"
cat "$work/results/thermal-trace.log"
~~~

The driver builds the matrices, verifies the proposed vectors and bounds every omitted part of the spectrum that enters a certificate. With 24 CPU threads on a Xeon Gold 6148 the full run took 19 min 19 s. Peak sampled aggregate resident memory was about 12.8 GiB. Allow additional memory for different BLAS implementations. The output directory must be new.

For an automated run, use the exit code of each command and the `OK` file. Keep the commit ID, `endpoints.json` and the per-stage logs and status files. A successful calculation prints

~~~text
PASS four finite inequalities: F224(8) < 67.3; x224 > -0.00132; x312 > -0.000261; x2496 < 0.
~~~

### Run all three checks unattended

On a Linux machine with the dependencies above, paste this block into Bash at the root of a clean checkout. It stops on the first unsuccessful command and saves the logs together with the exact Git revision. The two compute-intensive steps run in sequence.

~~~bash
set -euo pipefail
out=$(mktemp -d)
echo "Verification directory: $out"
git rev-parse HEAD | tee "$out/revision.txt"
sha256sum --check --quiet SHA256SUMS
python3 -B verify.py 2>&1 | tee "$out/replay.log"
bash lean/verify.sh --cache 2>&1 | tee "$out/lean.log"
python3 -B -u certificates/full_check.py "$out/results" --jobs 6 2>&1 | tee "$out/numerical.log"
test -f "$out/results/OK"
echo "All three checks passed. Logs: $out"
~~~

## The four numbers that connect the checks to Lean

Set $h_n=H_n/J$ and take $K=4.76124821542906$ exactly. We add the same constant per site to every energy to keep the exponentials manageable. The shift cancels in all energy differences. Define

$$
G_n=h_n+nKI,\qquad
x_n=\min\mathrm{spec}(G_n),\qquad F_n(t)=\mathrm{Tr}\exp(-tG_n).
$$

The $x_n$ are shifted **total energies**. The trace includes the ground state and every excited state with its multiplicity.

| Lean input | Required inequality | What the independent computation established |
| --- | --- | --- |
| [`heat`](certificates/records/thermal-trace.log) | $F_{224}(8)\le67.3$ | $F_{224}(8)\le67.119056810$ |
| [`lo224`](certificates/records/energy.log) | $x_{224}\ge-0.00132$ | $x_{224}>-0.00132$ |
| [`lo312`](certificates/records/energy.log) | $x_{312}\ge-0.000261$ | $x_{312}>-0.000261$ |
| [`hi2496`](certificates/records/endpoints.json) | $x_{2496}\le0$ | $x_{2496}<-2.69604\times10^{-11}$ |

**How can a trial state give a lower energy bound?** A trial state usually gives an upper bound. Here we first prove a fixed-size gap of at least $2J/n$. For any trial vector $\phi$ this makes

$$
P_n(y)=\langle\phi,(G_n-yI)(G_n-(y+2/n)I)\phi\rangle
$$

nonnegative at the true ground energy $y=x_n$. A smaller ring supplies a lower endpoint $L\le x_n$ because $x_n/n$ is nondecreasing along even lengths. If the convex quadratic is negative at $L$ and $U>L$, it is negative throughout that interval. The ground energy must therefore lie above $U$. The checker verifies both signs at each of 33 lengths. A [separate integer witness](certificates/records/stationary.log) also establishes the upper sign at 2496 sites.

**How can eight sites control a 224-site trace?** Read the partition function along the ring. A spatial eigenvalue contributing $\lambda^8$ at length eight contributes $(\lambda^8)^{28}$ at length 224. Five twists bound the part invariant under spin rotations. An auxiliary calculation locates a scalar eigenvalue, and an imaginary twist bounds the remaining contributions. The independent calculation checks all 1,250 nonempty physical blocks and 63 auxiliary blocks. See [the numerical methods](certificates/METHODS.md) for the integer tests and rounding bounds.

**How do four inequalities cover every even length?** The partition function can be read in two directions. Cooling raises the thermal weights to a power. Lengthening the ring does the same to the spatial weights. The proof tracks concentration in both lists. One of three starting lengths must work, and the [finite schedules](lean/Haldane/Certificates/) take it to a regime where [induction](lean/Haldane/Tail.lean) gives a common bound for the entire tail. The proof covers the even lengths between successive steps as well.

## Further reading

The four-site calculation in Section 1 and the diagram on page 3 give a short introduction. For the argument starting directly from the four numerical inequalities, go to Sections 6 and 7. Appendix A derives the moment bounds, and Appendix B explains the checks.

The proof builds on the OpenAI [periodic spin-one argument](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026/paper.pdf) and uses components of [Sirui Lu's CertifiedGaps](https://github.com/LionSR/CertifiedGaps). Lu's [spin-two calculation](https://github.com/LionSR/CertifiedGaps/blob/22b2759e0790197b83e2571b465aa8dc69ebc0be/models/spin2/README.md#L1346-L1351) describes a related criterion using a 256-site trace. For physical context, [Schollwöck and Jolicoeur](https://arxiv.org/abs/cond-mat/9501115) found early numerical evidence for the spin-two gap. [Todo and Kato](https://arxiv.org/abs/cond-mat/9911047) and [Ueda and Kusakabe](https://arxiv.org/abs/1104.3633) estimated a gap of about $0.089J$. The theorem gives a rigorous lower bound that holds uniformly in the ring size.
