# Verification log for Problem 87

13 December 2026. The starting point was the [296-site numerical route](https://github.com/yuand17/open-math-agents/blob/360fe3a4863aee21fcf0d5c31a07799fed4b7f1a/evidence/physics/spin-two-heisenberg-chain-haldane-gap/yuand17-2/run.py). A finite power comparison now checks the 4736-site sign directly. The four-case schedule uses 149 joint transitions. Doubling covers all remaining even lengths.

1. The [inputs](../physics/run.py) were recomputed in isolation. All 40 energy endpoint signs passed. The trace cap rounded up to six decimal places was $4790.818262$. The positive contribution discarded in the large-ring comparison was bounded by $10^{-13}$ against a term below $-10^{-10}$, after normalization by the leading transfer power.
2. The [Lean build](../lean/Check.lean) checked the concrete Hamiltonian and 22 axiom reports. A redundant concrete test using large finite instances had been stopped during development. The final test checks the identities symbolically at arbitrary length. All 168 local compiled modules matched between the final build and the replay.
3. The fresh kernel replay passed. The Lean kernel and Nanoda also checked a separate export of five targets, covering 58,510 declarations.
4. The [negative controls](../tests/negative.py) rejected disabled assertions, a missing dominant transfer mode and an exaggerated purity bound.

The [verification trace](trace/verification.jsonl) is an extract of terminal commands and observed outputs. Commands are shown relative to the package root. The [combined output](check_output.txt) records the integrated local verification. Neither file is an OpenPhysics-Bench score or a complete session export.
