# The spin-two Heisenberg gap from three finite bounds

Verification note and submission by **Dong Yuan**.

[Read the proof](paper/spin2-120000.pdf) · [TeX source](paper/spin2-120000.tex) · [Lean theorem](lean/SpinTwoRing.lean) · [Numerical method](physics/README.md)

On each even periodic ring with $N\ge4$, use the isotropic antiferromagnetic spin-two Hamiltonian $H_N(J)=J\sum_i\mathbf S_i\cdot\mathbf S_{i+1}$ with $J>0$. Order the full spectrum with multiplicity, starting at zero. We obtain

$$
\inf_{N\ge 4,\ N\ \mathrm{even}}
\bigl(E_1(N;J)-E_0(N;J)\bigr)>\frac{J}{120000}.
$$

This compact verification builds on the [earlier spin-two argument](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/bbbf7a2820ca1890d9667581543381b16872abbd/README.md) of Dong Yuan, Weikang Li, Si Jiang and Qi Ye and the [296-site calculation](https://github.com/yuand17/open-math-agents/blob/360fe3a4863aee21fcf0d5c31a07799fed4b7f1a/evidence/physics/spin-two-heisenberg-chain-haldane-gap/yuand17-2/README.md). It uses a different shift and three inputs, with a direct finite variational test on 4736 sites. The previous lower bound and its numerical certificates are unnecessary here.

## Verification boundary

Set $K=4.761248216$ exactly and $G_N=H_N(1)+NK I$. The three external inequalities are

$$
\mathrm{Tr} e^{-(23/4)G_{296}}\le4800,\qquad
\min\mathrm{spec}G_{296}\ge-1/4440,\qquad
\min\mathrm{spec}G_{4736}\le0 .
$$

The [program](physics/run.py) recomputes these inequalities, with its error assumptions and bounds in Sections 2–5 of the note. The [Lean project](lean/README.md) proves the analytic implication from the explicit spin matrices and these bounds. In particular, it checks all four branches and the continuation to every even length. The finite estimates are hypotheses in Lean. The proof uses no assumption that the gaps converge. It addresses the periodic spin-two case of the Haldane conjecture.

The [Lean receipt](https://isitsolved.com/lean/receipts/5b743060d9a6) checks four theorems from the [original submitted archives](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/tree/b5a4e14cd33e3a37a999146d783f65101b70e994/dist). This revision adjusts the Markdown for GitHub rendering. Only the README files and the Lean README checksum differ inside the two ZIPs. All proof sources, executable checks, input data and PDF are unchanged.

## Reproduce

Download the repository at this revision or check out the `verification/spin2-120000` branch. Use Python 3.12, NumPy 2.2.6, Bash, Git and elan. The initial dependency setup needs a network connection. The checks themselves can run offline.

~~~sh
python -IB verify.py --cache
~~~

Subsequent runs can omit `--cache`. Use `--fresh` to replay the complete Lean environment or `--independent` to check the exported declarations with both the Lean kernel and Nanoda. Alternatively, use either archive independently.

- [Numerical ZIP](dist/spin2-120000-physics.zip) · Run `python -IB run.py --inputs-only` for the three inputs. The default `python -IB run.py` also checks the scalar part of an alternative schedule and the sharper upper estimate in Section 7 of the numerical README.
- [Lean ZIP](dist/spin2-120000-lean.zip) · Unpack in an empty directory and follow its README. The main module `SpinTwoRing` proves `periodic_gap`, `uniform_even` and `even_liminf`. The last theorem bounds the liminf by $2J$ from above. The numerical package's additional upper endpoint $0.587493286J$ has its own written proof outside Lean.

## Recorded checks

| Check | Result |
| --- | --- |
| [Three numerical inputs](evidence/inputs.log) | 37.22 seconds on one CPU |
| [Numerical interval](evidence/official.log) | 38 seconds in an offline local sandbox with a 2 GiB memory cap |
| [Rebuild of the Lean ZIP](evidence/exact.log) | 108.99 seconds on six CPUs after dependency setup |
| [Independent kernel replay](evidence/release.log) | 597.46 seconds including the imported libraries in the replay |
| [Export checks](evidence/pair.log) | Lean and Nanoda accepted 58,510 declarations |
| [Negative controls](evidence/reject2.log) | A missing transfer mode and an inflated purity were rejected |

The logs omit local paths, process identifiers and machine-specific command lines. The final ZIP rebuild matched the 168 replayed project modules byte for byte. The only reported axioms are propositional extensionality, classical choice and quotient soundness.

**AI use.** OpenAI Codex assisted with the mathematics, numerical search, implementation, verification, Lean proofs and preparation of this note. The credited methods and dependencies are described in the paper and in the Lean and numerical READMEs. Third-party components retain their own license notices.
