# Local transfer and physical insertions for the 1573-dimensional trial

These inequalities bound the local operators in the 224- and 312-site calculations. For the remaining steps see the [integer arithmetic](arithmetic.md) and the [spectral enclosures](long-rings.md).

## Physical spin and two binomial gauges

Take $J=1$, $h=\mathbf S_i\cdot\mathbf S_{i+1}$, $Y=h+\kappa I$ with $\kappa=4.76124819623059$ exactly. This is the shift in the trial state, including on the diagonal of every bond insertion. All site indices run from zero to four. In the normalized symmetric four-qubit state with $a$ ones, $S^z=a-2$. Each output with $a+1$ ones has $a+1$ predecessors under the sum of the four raising operators. The coefficient is $(a+1)\sqrt{\binom4{a+1}/\binom4a}=\sqrt{(4-a)(a+1)}$. Lowering gives $\sqrt{a(5-a)}$. These trial calculations use the unsigned physical Hamiltonian. Its off-diagonal exchanges have positive signs.

Write $w$ for the product of site binomials and $W$ for its diagonal matrix. For the move $(a,b)\to(a+1,b-1)$, the exchange entry of $W^{-1/2}YW^{1/2}$ is $(a+1)(5-b)/2$ in [scalar_transfer.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/scalar_transfer.py), lines 50–60, and [shuffle_gram.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/shuffle_gram.py), lines 17–55. The reciprocal gauge in [physical_low.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/sources/physical_low.py), lines 107–158, gives $(4-a)b/2$. The respective factors to recover the orthonormal amplitude are $\sqrt{w_{\rm out}/w_{\rm in}}$ and its reciprocal. For instance, $(0,2)\to(1,1)$ gives $3/2$ and $4$ before rescaling, both $\sqrt6$ afterwards. Reversing the move interchanges the formulas for the two site roles. The direct code's positive offset $4\cdot5^{n-2-i}$ follows from the two changed base-five digits at bond $i$.

## Tensor normalization and similarity

Compare [the trial decoder](../verification/research/integer-spin/2026-12-01_yuand17_ad16b1b8/workers/variational/stationary_trial.py) with [stationary_recheck.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/stationary_recheck.py), lines 27–70. Because the repeated spins in [the trial](../verification/research/integer-spin/2026-12-10_yuand17_10de5579/workers/field26/energy/trial_further.json) are sorted, the row-first decoder consumes precisely the same allowed multiplicity blocks $M_{jl}$ in both implementations.

Use binary monomials $x^a y^{2l-a}$ with $J_+=x\partial_y$, $J_-=y\partial_x$. The second decoder applies $(\partial_x\partial_{y'}-\partial_y\partial_{x'})^t$ with $t=2+l-j$ to two monomials of degrees four and $2l$ and then identifies the variables. The determinant of derivatives commutes with simultaneous rotations. Thus its angular array obeys the first decoder's generator recursions. At physical digit four and input digit zero only the positive term survives. The highest entry and primitive greatest-common-divisor normalization fix the sign and scale. With $D_l(q)=\binom{2l}{l+q}$ the orthonormal tensor entry for $m=a-2$ is

$$
 A_m(j,q+m;l,q)=
 \frac{G_j M_{jl}G_l^{-1}}{10^{16}}\enspace
 P_a^{jl}(j+q+m,l+q)\sqrt{\frac{\binom4a D_l(q)}{D_j(q+m)}} .
$$

Here $P_a^{jl}$ is that primitive angular array. The sum of the squared angular factors for fixed output row is independent of the row by covariance, as also checked in `one`. Denote it by $c_{jl}$. The factor $\sqrt{c_{jl}}$ enters the normalized multiplicity leg once. The angular factor in [magnetic.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/magnetic.py), lines 164–175, divides by this same factor.

For a word $u$ of site digits, let $A_u=\prod_i A_{u_i-2}$ in spatial order. The periodic amplitude is $\mathrm{Tr}\ A_u$, so the similarities cancel exactly. Vectorization gives the insertion $\Phi_O(X)=\sum_{u,v}O_{vu}A_uXA_v^\dagger$ and squared trial norm $\mathrm{Tr}(T^N)$ with $T=\Phi_I$ on one site. The trace counts all virtual matrix coordinates. No averaging over physical words occurs.

For the angular reduction see [core.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/core.py), lines 53–74 and 180–249, and [integer_blocks.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/integer_blocks.py), lines 63–129. The raising commutator on the highest diagonal for spin $s$ gives the entries

$$
 u(q)=\frac{\binom{j+k-s}{k+q}}{\sqrt{D_j(q+s)D_k(q)}},
 \qquad -k\le q\le j-s .
$$

Its squared norm is $g_{jk}$. At $q=-k$ only the numerator equals one. The input binomial denominators cancel against the two incoming Kraus factors, and the output denominator cancels when extracting the coefficient. Thus the radical contains $g_{jk}/(g_{lh}c_{jl}c_{kh})$ for input $(l,h)$. Transposition and the virtual half-turn send $q$ to $-q-s$ with phase $(-1)^{j+k-s}$. The two orbit entries have equal norm. Folding adds the reversed input only for a two-element orbit and multiplies by the square root of output over input orbit size. Fixed points have parity $(-1)^s$. The [geometry log](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/primary/logs/geom.log) covers all 42 labels with total magnetic count $1573^2$.

In `core.py` lines 95–148, $G_j$ is the frozen matrix on the $2^{-120}$ grid. The two inverse updates use denominator $p b^2$ for prior denominators $p,b$. The bound $\eta=\max_j\Vert I-G_jH_j\Vert_F<2^{-120}$ implies invertibility. For $\widetilde B_{jl}=\sqrt{c_{jl}}G_jM_{jl}H_l/10^{16}$ the exact leg is $\widetilde B_{jl}(G_lH_l)^{-1}$. Using the checked norm below 64, and at most 43 rows and columns, the stored integer leg divided by $2^{128}$ has error at most $64\eta/(1-\eta)+43\cdot2^{-128}<2^{-110}$ in Frobenius norm.

## Positive maps on the full virtual space

For the cone tests `scalar_transfer.legs` further divides each stored integer by $\sqrt{c_{jl}}$ and truncates toward zero, allowing the use of primitive angular coefficients. Since $c_{jl}<2^{30}$, the normalized leg error becomes less than $2^{-110}+43\cdot2^{15-128}<2^{-106}$. The normalized angular factors have squared sum $2j+1$ over all physical and magnetic indices. Over 46 disjoint blocks, each Kraus error squared is at most $46\cdot21\cdot2^{-212}<2^{-200}$. This rounding keeps covariance exact.

At the lowest output row the terminal magnetic number for two digits is $4-a-b-j$. Its binomial weight stays constant on every exchange transition. The two physical binomials make the first gauge above self-adjoint in the weighted product. This explains the placement of the weights and the application of one bond on each side for $Y^2$ in `scalar_transfer.table`. In [positive_abs.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/positive_abs.py), lines 10–58, the eigenvalues of $2h$ are $e_r=r(r+1)-12$ for $r=0,\ldots,4$, from the two-site total spin square. The polynomial projectors are checked for their eigenvalue, scaled idempotence, rank and sum. With common multiplier $s$ and $H=10^{14}$ the weight $\sum_r|H\kappa+He_r/2|^m P_r$ represents $sH^m|Y|^m$ in this same gauge. For $m=2$ the full path Gram arrays must agree with the weighted two-sided construction up to $s$.

For $O\ge0$ a factorization of $O$ gives Kraus operators for $\Phi_O$. Thus $\Psi=\Phi_O^{\ast}\Phi_O$ preserves positive order. Covariance preserves scalar blocks in both directions. Writing $A_p$ for the integer path product and $B_p=\sum_t G_{pt}A_t$ for the Gram combination, [positive_cone.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/positive_cone.py), lines 9–25 and 43–63, computes

$$
 Y_j=\sum_{l,p} A_p X_l B_p^{\mathsf T},
 \qquad
 Z_l=\sum_{j,p}(2j+1)A_p^{\mathsf T}Y_j B_p .
$$

The scalar-block inner product has weight $2j+1$. For forward denominator $d$ the resulting block of $\Psi(X)$ is $Z_l/((2l+1)d^2)$. The tests use $d=2^{256}$ for $T$, $2^{512}H^2$ for the squared insertion and $2^{512}sH^m$ for the projector construction. The integer congruence test for each witness and slack requires a symmetric input and strict positive diagonal dominance after a square change of coordinates. This forces the change of coordinates to be nonsingular and proves positive definiteness in the original coordinates.

Consequently $\Psi(X)\le b^2X$ for a positive definite $X$ on the full virtual space. The maximal eigenvalue of this Hilbert–Schmidt self-adjoint positive semidefinite map admits a Hermitian eigenmatrix by taking Hermitian parts. Bounding that eigenmatrix between $\pm cX$ and iterating proves the norm bound $b$ for the original map. No location of the maximal singular vector is presumed.

The [ordinary and squared tests](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/primary/logs/cone.log) report $1.01,4.2$ and the [absolute test](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/primary/logs/abs.log) reports $1.04,4.2$. One can restore the legs without a separate marginal estimate. For a unit vector $u$, the rank-one positive matrix $\widehat A_m uu^\dagger\widehat A_m^\dagger$ lies below $\widehat T(uu^\dagger)$, whose Frobenius norm is at most $1.01$. Thus $\Vert\widehat A_m\Vert^2\le1.01$, and the exact and approximate Kraus norms are below two. Telescoping a word pair costs at most $5^{2n}162(2n)3^{2n-1}2^{-100}<10^{-20}$ for $n=1,2$. The exact induced Hilbert–Schmidt norms therefore obey

$$
 \Vert T\Vert\le1.011,\qquad \Vert\Phi_{|Y|}\Vert\le1.041,\qquad \Vert\Phi_{Y^2}\Vert\le4.201 .
$$

## Physical norm bounds and omitted insertions

For $X=U|X|$ and $Z=V|Z|$, put $L_a=|Z|^{1/2}V^\dagger A_aU|X|^{1/2}$ and $R_b=|Z|^{1/2}A_b|X|^{1/2}$. The Hilbert–Schmidt pairing is $\sum_{a,b}O_{ba}\langle R_b,L_a\rangle$. For $O=PMQ$ with $P,Q$ Hermitian, multiplying the two families by $Q,P$ gives squared norms $\mathrm{Tr}\ |Z^\dagger|\Phi_{Q^2}(|X^\dagger|)$ and $\mathrm{Tr}\ |Z|\Phi_{P^2}(|X|)$. Cauchy–Schwarz gives

$$
 \Vert\Phi_{PMQ}\Vert\le\Vert M\Vert_{\rm op}\sqrt{\Vert\Phi_{P^2}\Vert\Vert\Phi_{Q^2}\Vert}.
$$

Choosing $P=Q=|Y|^{1/2}$ and $M=\mathrm{sgn}\ Y$ controls the indefinite insertion. Choosing identities on $n$ sites gives $\Vert\Phi_M\Vert\le1.011^n\Vert M\Vert_{\rm op}$. For a word of $k\ge2$ visits to $\ell$ consecutive bonds, take its first and last factors as $P,Q$. Each squared insertion leaves $\ell-1$ identity sites. The middle norm is at most $9^{k-2}$. Thus the bounds in [recheck.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/long2/recheck.py), lines 33–46, are valid after counting onto words and dividing by $k!$. Order reversal pairs the words, so their sum preserves transpose parity.

## The 22 physical tables and their use

There are two constructions of the exact operator on $n=\ell+1$ sites. The first expands $(\sum_{i\in S}Y_i)^k$ for every nonempty subset of bonds with sign $(-1)^{\ell-|S|}$. Every ordered word using a proper subset cancels, including words containing diagonal terms. The empty subset contributes zero. The [direct comparison](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/sources/physical_low.py), lines 35–105 and 107–170, rounds the normalized entries including $1/k!$ toward zero at $2^{-165}$. Rounding adds at most $5^n2^{-165}$ to the Frobenius error. The approximate norm contracts both complete wing Gram matrices after applying the central connector, so it includes entries absent from the exact support. The [direct log](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/primary/logs/physical.log) gives the largest upper bound for `pair44`, below $1.654\cdot10^{-28}$.

In the [shuffle comparison](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/shuffle_gram.py), lines 57–216, removing all occurrences of the newest bond uniquely recovers the previous word, inserted marks and positions. Identity slots remain available for later insertions. The last multiplication may merge proportional one-site matrices since no further shuffle is needed. Right layers reverse order and transpose their auxiliary indices only. The exact chain has denominator $(2H)^k k!$ and the table denominator is $2^{110(n+1)}$, counting the connector. The extra identity at the connector carries unit weight. Every physical label contributes $12w_{\rm out}/w_{\rm in}$ to the exact norm contraction or $12\sqrt{w_{\rm out}/w_{\rm in}}$ to the cross contraction. The latter belongs to $\mathbb Z[\sqrt6]$. The integer sign test branches on the signs before squaring. The [shuffle log](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/primary/logs/shuffle.log) covers all ten pair and twelve one-ended arrays. The least exponents are 92 for pairs and 95 for each side alone.

The same table digest appears in [low_tables.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/low_tables.py), lines 19–43, and [measure4b.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/measure4b.py). The symbol $5a+b$ represents input $a$, output $b$, hence the virtual action $A_{a-2} X A_{b-2}^{\mathsf T}$. Its adjoint uses $A_{a-2}^{\mathsf T}X A_{b-2}$. [wide6.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/wide6.py), lines 115–231, adds $a-b$ to the magnetic difference on the right and subtracts it on the left. Direct layers start at the right endpoint and adjoints at the left. Equal-shift symbols on one edge form a weighted partial shift with norm equal to the largest absolute coefficient.

Even the weaker $2^{-81}$ physical error gives a transfer discrepancy below $10^{-23}$ for $n\le5$. In `recheck.py` lines 377–456 the error for each measured physical pairing includes this bound times the two vector norms. In each nominal residual the error is multiplied by the absolute nominal inverse-series coefficient and the source norm. The change in that coefficient uses the exact insertion bound. Orthogonal restriction cannot increase the error even if a frozen table breaks covariance.

**Reproducibility.** The cone logs show the outcomes without storing the integer witnesses. A new calculation must regenerate them. Run all scripts with assertions enabled. [The rebuild driver](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/rebuild.py) requires assertions and clears `PYTHONOPTIMIZE`. The shuffle program independently enforces assertions and suffices for the stated table error.
