# The spin-2 Haldane gap on one CPU core

**Verification note by Dong Yuan** · [Proof (PDF)](paper/spin2-120000.pdf) · [TeX source](paper/spin2-120000.tex) · [Numerical certificate](physics/README.md) · [Lean proof](lean/README.md)

This branch makes it practical to verify a positive gap on **one CPU core with 8 GiB of RAM and no GPU**. It gives the weaker bound **$J/120000$**. With dependencies cached, allow about 11 minutes to recompute the numerical inputs and build the Lean proof from source. The two checks run in sequence.

For the stronger **$J/6200$** bound, see the [main branch](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/tree/main). Both branches study the same Hamiltonian and can be verified independently.

## Verification time and memory

We timed the numerical and Lean checks separately on Linux with an Intel Xeon Gold 6148. The 11-minute estimate combines the first two rows. It includes a clean build of the Lean project and excludes the one-time setup of Lean and Mathlib.

| Check | CPU cores | Elapsed | Memory |
| --- | ---: | ---: | --- |
| [Three numerical inputs](evidence/inputs.log) | 1 | 37 s | 2 GiB limit |
| [Lean build and statement checks](evidence/one.log) | 1 | 10 min 2 s | 3.35 GiB peak PSS, 8 GiB limit |
| [Same Lean checks in parallel](evidence/exact.log) | 6 | 1 min 49 s | 5.24 GiB peak PSS, 12 GiB limit |

We measured [458 MiB of peak resident memory](evidence/measure.log) for the full numerical interval check. It also passed in [38 seconds in an offline sandbox](evidence/official.log) with one core and 2 GiB of RAM. The Lean figures use proportional set size (PSS) sampled across the build processes to account for shared memory.

## Run both checks

Use Linux, Bash, Git, Python 3.12 with `venv`, and [elan](https://github.com/leanprover/elan). The repository pins Lean and Mathlib. The first run needs network access to install dependencies.

~~~sh
git clone --depth 1 --single-branch --branch spin2-weaker-bound \
  https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture.git \
  spin2-weaker-bound
cd spin2-weaker-bound
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install numpy==2.2.6
LEAN_NUM_THREADS=1 python -IB verify.py --cache
~~~

The [driver](verify.py) checks both ZIPs against the source files, recomputes the three numerical bounds, builds `SpinTwoRing`, and checks the theorem statements and their axiom dependencies. Keep Python assertions enabled. A successful run ends with

~~~text
PASS: three external numerical checks and the Lean implication.
~~~

For subsequent offline runs, activate the same environment and use `LEAN_NUM_THREADS=1 python -IB verify.py`. To use six Lean threads, set `LEAN_NUM_THREADS=6`. The numerical verifier sets the BLAS thread count to one.

## What is proved

Consider the isotropic spin-two Heisenberg antiferromagnet on an even periodic ring with $J>0$.

$$
H_N(J)=J\sum_{i=0}^{N-1}\mathbf S_i\cdot\mathbf S_{(i+1)\bmod N},\qquad \mathbf S_i^2=6I.
$$

Write $E_0(N;J)$ and $E_1(N;J)$ for the two lowest eigenvalues of the full Hamiltonian, counting multiplicity. The [main theorem](lean/SpinTwoRing.lean) gives a strict uniform bound over all even lengths starting at four.

$$
\inf_{N\ge 4,\ N\ \mathrm{even}}\bigl(E_1(N;J)-E_0(N;J)\bigr)>\frac{J}{120000}.
$$

The computation stays small because the thermal estimate uses six sites and the energy estimates use only the first two moments of trial states on rings of up to 296 sites. At 4736 sites, a single integer-power comparison controls the remaining contribution. The verifier never constructs the full matrix for either large ring.

## What Python and Lean check

At unit exchange set $K=4.761248216$ exactly, $G_N=H_N(1)+NK I$ and $x_N=\min\mathrm{spec}(G_N)$. The energy bounds below use total shifted energies.

$$
\mathrm{Tr}\exp[-(23/4)G_{296}]\le4800,\qquad
x_{296}\ge-1/4440,\qquad x_{4736}\le0.
$$

1. **Python** recomputes these three inequalities from the embedded trial coefficients. [Sections 2–5 of the proof](paper/spin2-120000.pdf) give the derivation and rounding bounds. To run just this step, use `python -IB physics/run.py --inputs-only`.
2. **Lean** takes these inequalities as explicit hypotheses. Starting with the spin matrices, it proves the spectral comparisons, checks four exhaustive cases and 149 finite transitions, then extends the bound to every even length by doubling. To run just this step after setup, use `LEAN_NUM_THREADS=1 bash lean/verify.sh`.

[Is it solved?](https://isitsolved.com/lean/receipts/5b743060d9a6) rebuilt the project and accepted all four submitted Lean theorems. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The receipt covers the formal implication from the three numerical bounds.

## Additional checks and downloads

- `bash lean/verify.sh --fresh` also [replays the entire imported environment](evidence/release.log) in an empty Lean kernel. This took about 10 additional minutes.
- `bash lean/tools/verify-nanoda.sh` runs the [Lean and Nanoda export checks](evidence/pair.log). They verified 58,510 declarations in about three minutes after the build.
- [Lean ZIP](dist/spin2-120000-lean.zip) · [Numerical ZIP](dist/spin2-120000-physics.zip) · [Original submitted archives](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/tree/b5a4e14cd33e3a37a999146d783f65101b70e994/dist). Inside the ZIPs, only the README files and the Lean README checksum differ from the submitted versions.

Running `python -IB physics/run.py` without `--inputs-only` also checks a second propagation schedule and the scalar estimates for an upper bound of $0.587493286J$ on the even-length liminf. See Section 7 of the [numerical notes](physics/README.md) for the variational argument. The Lean theorem `SpinTwoRing.even_liminf` uses a separate upper bound of $2J$.

## Credits

This verification builds on the [spin-two proof](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/bbbf7a2820ca1890d9667581543381b16872abbd/README.md) by Dong Yuan, Weikang Li, Si Jiang and Qi Ye and the [296-site calculation](https://github.com/yuand17/open-math-agents/blob/360fe3a4863aee21fcf0d5c31a07799fed4b7f1a/evidence/physics/spin-two-heisenberg-chain-haldane-gap/yuand17-2/README.md). OpenAI Codex assisted with the mathematics, trial search, implementation, verification, Lean proofs and exposition. Third-party components retain their own license notices.
