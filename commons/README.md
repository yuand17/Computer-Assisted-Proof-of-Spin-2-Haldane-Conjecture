# Problem 87 · The spin-2 Heisenberg endpoint

[Problem statement](https://openrsi.foundation/openrsi-physics/#task-frontier-haldane-s2) · [Written proof](../paper/spin2-120000.pdf) · [Lean theorem](../lean/SpinTwoRing.lean) · [Numerical derivation](../physics/README.md)

At $t=1$ the proposed computer-assisted proof gives a common gap strictly above $J/120000$ on every even periodic ring of length at least four. It concerns the full spectrum. The earlier [four-input argument](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/paper/spin2-en.tex) is the source of the spectral method. Here the smaller numerical calculation supplies three inequalities to Lean. The verification uses no projector-endpoint extrapolation.

## Reproduce from the repository root

Use Python 3.12 with NumPy 2.2.6, Bash, Git and elan. Run the first command once with network access for dependency setup. The second command checks the project from prepared dependencies.

~~~sh
python -IB verify.py --cache
python -IB verify.py --fresh
~~~

To inspect the parts separately, run the following after setup.

~~~sh
python -IB physics/run.py --inputs-only
bash lean/verify.sh
python -IB tests/negative.py
~~~

The first command recovers the three bounds under the stated floating-point model. The second checks the Lean implication from these bounds. The third tests rejection of deliberately incorrect inputs. The optional independent check uses `bash lean/tools/verify-nanoda.sh` with Nanoda and Lean's export tools installed.

[File index](submission/manifest.json) · [Local output](check_output.txt) · [Work log](log.md) · [Redacted verification trace](trace/verification.jsonl)

This package is submitted for community review. It includes work after the benchmark freeze and does not claim a registered L4 checker verdict. The [public task card](https://huggingface.co/datasets/OpenPhysics-Bench/frontier-haldane-s2) describes the separate benchmark.

The [original tested archives](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/tree/b5a4e14cd33e3a37a999146d783f65101b70e994/dist) have a separate immutable revision. This revision fixes Markdown display on GitHub. Only README files and the Lean README checksum changed inside the ZIPs.
