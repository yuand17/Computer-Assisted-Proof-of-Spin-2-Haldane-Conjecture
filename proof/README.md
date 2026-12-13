# Guide to the proof

The [paper](../paper/spin2-en.pdf) gives the complete argument in reading order. These notes expand the derivations behind particular steps and connect the formulas to the [verification code](../verification/README.md). Section numbers refer to the English paper. See the [Lean proof](../lean/README.md) for the formal argument and the [numerical checker](../certificates/README.md) for a full reconstruction. Equation numbers within a note are local to that note.

## The four quantities to check

Write $E_0(n)$ for the ground energy. The shift $K=4.76124821542906$ is an exact decimal used to keep the exponents manageable. Set

$$
G_n=H_n/J+nKI,\qquad x_n=E_0(n)/J+nK,\qquad
F_n(t)=\operatorname{Tr}e^{-tG_n}.
$$

The shift leaves the gap unchanged. The propagation argument uses the following four estimates. In the code, $a_n=-x_n$. Both denote totals for the entire ring. Only the density comparison divides by the length.

| Estimate | How it enters | Calculation |
|---|---|---|
| $x_{224}>-0.00132$ | Limits the ground-state contribution at 224 sites. | [Energy tests](long-rings.md) |
| $x_{312}>-0.000261$ | Supplies the first bound for the three possible starts. | [Filtered trial](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/long_signs.py) |
| $x_{2496}<0$ | Rules out failing all three starts in succession. | [Limiting trial slope](long-rings.md) |
| $F_{224}(8)<67.3$ | Bounds the total thermal weight, including excited states. | [Five twists](thermal-trace.md) and [auxiliary trial](auxiliary.md) |

## Reading by question

| Question | Paper | Detailed notes |
|---|---|---|
| Could an excited singlet lie below the triplet? | §2 | [Determinant comparison and reflected fields](ordering.md) |
| Why does one spatial spectrum work at all even lengths? | §3 | [Turning the gate, taking the limit and separating the top eigenvalue](spatial.md) |
| How can a trial state yield a lower energy bound? | §4 | [Short rings through 38 sites](short-rings.md), [magnetic basis and moment identities](magnetic.md), [intermediate rings through 164 sites](intermediate-rings.md) |
| How are the long-ring moments bounded? | §4 and Appendix A | [Local operators](local-maps.md), [integer error bounds](arithmetic.md), [roots and remaining spectrum](long-rings.md) |
| How can eight sites help bound a trace at 224 sites? | §5 | [Twisted traces](thermal-trace.md) and [the 137-dimensional boundary trial](auxiliary.md) |
| How do the four inequalities control every length? | §§6–7 | [Three cases and power sums](propagation.md), [finite iteration](rate.md), [analytic continuation](tail.md), [alternative invariant](invariant.md) |
| What changes on the infinite chain? | §8 | [Limits on growing intervals](bulk.md), [averaging exchanges of two copies](swap.md), [alternative uniqueness proof](uniqueness.md) |
| Why does the 146-site check have two follow-ups? | Appendix B | [Tighter insertion bounds](insertions.md) and [reproduction instructions](../verification/README.md) |

## Two points worth checking by hand

**The direction of the energy bound.** For a trial vector $\psi$, form the quadratic

$$
P_n(y)=\langle\psi,(G_n-yI)(G_n-yI-2I/n)\psi\rangle.
$$

The fixed-size gap $2J/n$ implies $P_n(x_n)\ge0$. Suppose a smaller ring has already given $x_n\ge R$ by monotonicity of the energy density. If $P_n(R)<0$ and $P_n(U)<0$ with $R<U$, convexity excludes every point of $[R,U]$. This proves $x_n>U$. The [endpoint tests](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/relay2/endpoint.py) repeat this argument. The accepted sequence goes directly from 146 to 164 sites.

At 312 sites the trial uses $\kappa=4.76124819623059$ inside its filter. The energy comparison still uses $K$. The [independent calculation](../certificates/records/energy.log) retains all 38 exterior responses through order four. The [earlier alternative](records/alternate.log) used a different selection of responses.

**The strict infimum.** Once the two trace ratios are large enough, every new interval of lengths inherits a common gap bound. The [independent arithmetic](../verification/research/integer-spin/2026-12-12_yuand17_357536b6/independent_rate.py) reaches widths 15016, 15764 and 15940 for the three cases. These are parameters of the trace inequalities. In each case the [tail estimate](tail.md) exceeds $6.9/41085>1/6200$ in units of $J$. The finitely many earlier comparisons are strict, so taking the infimum preserves the strict bound.

The infinite-chain argument uses concentration in both directions in addition to the periodic gap. Its conclusion for the ground-state Hamiltonian is a gap **at least** $J/6200$. A uniform spectral gap for chains with free ends is outside the claim.

## Source records

These notes expand the derivations and checks in the paper. The [verification package](../paper/spin2-verification.zip) preserves the numerical sources and measurements. Four additional records document the [signed product test](records/ktest.log), [measurement hashes](records/merge.log), [proposal index](records/proposal_index.json) and [alternative 312-site comparison](records/alternate.log).
