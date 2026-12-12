# Computer Assisted Proof of Spin-2 Haldane Conjecture

**Work done by Dong Yuan, Weikang Li, Si Jiang, Qi Ye**

Center for Quantum Information, Institute for Interdisciplinary Information Sciences, Tsinghua University

[First draft (PDF)](paper/spin2-en.pdf) · [LaTeX source](paper/spin2-en.tex) · [Proof guide](proof/README.md) · [Reproduce the checks](verification/README.md) · [Lean formalization](lean/README.md)

## How much energy does it take to excite a long spin chain?

Imagine a ring of atoms, each carrying spin 2. Each spin interacts with its two neighbors, and the interaction favors opposite orientations. The **spectral gap** is the energy needed to go from the ground state to the lowest excited state.

On a ring of four sites the gap is exactly $J$, the interaction strength. What happens as we add more sites? Even if every finite ring has a positive gap, those gaps could get arbitrarily close to zero. The spin-2 Haldane conjecture predicts that a positive energy cost survives.

Our manuscript, [*The periodic spin-two Haldane gap*](paper/spin2-en.pdf), presents a computer-assisted proof for independent review. For the isotropic Heisenberg antiferromagnet

$$
H_n=J\sum_{i=1}^{n}\mathbf S_i\cdot\mathbf S_{i+1},
\qquad J>0,\qquad \mathbf S_{n+1}=\mathbf S_1,
$$

the proposed bound is

$$
\boxed{\displaystyle
\inf_{\substack{n\ge 4\\ n\ \mathrm{even}}}
\bigl(E_1(n)-E_0(n)\bigr)>\frac{J}{6200}.}
$$

Here $E_0$ and $E_1$ are the two lowest energies in the **full Hilbert space**, counted with multiplicity. The number $J/6200$ is a lower bound. Section 8 treats the infinite chain separately, deriving uniqueness of the ground state and a gap of at least $J/6200$ under the same finite verifications.

## How can a finite calculation cover infinitely many rings?

1. **Identify the first excitation.** A calculation in one magnetization sector can miss an excited singlet. The [ordering argument](proof/ordering.md) rules out a singlet below the first triplet. It also gives a starting bound of $2J/n$, which becomes weaker as the ring grows.
2. **Check four inequalities.** The computation bounds the ground energy at three lengths and the thermal partition function at one length. A trial state alone gives an upper bound on the ground energy. The starting gap lets us turn measurements of that state into lower bounds as well.
3. **Read the same partition function in two directions.** One description tracks energies as temperature changes. The other tracks how weights change as sites are added. Comparing them lets us control entire intervals of lengths. Once both descriptions have one dominant weight, [an induction](proof/tail.md) covers every remaining even length.

For a first reading, start with the four-site example on page 2 and the diagram on page 3. The [proof guide](proof/README.md) connects each step to the calculations and the relevant sections of the paper.

## Run the checks

From the repository root, with Python 3.11 or newer and assertions enabled, run

```sh
python -B verify.py
```

This takes only the Python standard library. It checks the file hashes and runs all three tests in Appendix B using the saved matrix bounds. The last test deliberately reproduces an inconclusive result at 146 sites. Both corrected calculations must then pass all 62 sign tests. The final line should read

```text
All three checks passed using the recorded matrix enclosures.
```

The [verification guide](verification/README.md) explains the output and how to regenerate the large matrices on Linux. The [Lean formalization](lean/README.md) defines the Hamiltonian and proves the periodic bound under [five explicit hypotheses](lean/code/SpinSpatialLimit.lean). A [separate Lean proof](lean/recursion/README.md) checks the recursion from the four finite estimates under spectral assumptions. The paper gives the physical derivations and the infinite-chain argument.

Independent review and a full regeneration of the large matrix bounds with separately written code remain open.
