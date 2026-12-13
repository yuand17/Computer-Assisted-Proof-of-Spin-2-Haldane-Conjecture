# From ten sites to the energy bound at 38 sites

Use the periodic nearest-neighbor spin-two Heisenberg antiferromagnet, one bilinear bond per site, and divide energies by $J>0$. Write $x_n=E_n+nK$ with $E_n$ the full ground energy and $K=4.76124821542906$ exact. Given $\Delta_n\ge 2/n$ and nondecreasing $x_n/n$ for even lengths, the recorded short comparisons give **$x_{38}>-0.083400$**. See the [ordering proof](ordering.md) and Sections 2–3 of the [manuscript](../paper/spin2-en.pdf) for the two analytic inputs.

## Ten sites

Put $a_i=m_i+2$ for spin projections $m_i$. Every integer-spin multiplet meets magnetization zero. The enumeration joins complementary five-digit sums to give all words of sum 20. The sublattice sign reverses each off-diagonal sign in $80I-2H_{10}$, including across the seam. Every diagonal lies in $[0,160]$. For the row $(a,b)$ and allowed column $(a+1,b-1)$ the ladder product is $\sqrt{(4-a)(a+1)b(5-b)}$. Multiplying on the left by the square root of the binomial product and on the right by its inverse contributes $\sqrt{(a+1)(5-b)/((4-a)b)}$. Thus [ten_independent.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/ten_independent.py), lines 19–43, uses $(a+1)(5-b)$ with explicit boundary masks. Exchange $a,b$ for the other move.

The action preserves cyclic rotations. Repeated target indices count separate moves. Lift the positive representative vector $u$ to every word. Writing $M$ for the transformed matrix and $P=\mathrm{diag}(u)$, the row sums of $P^{-1}MP$ are $(Mu)_i/u_i$ throughout the full sector. Their maximum bounds the spectral radius. No orbit-size factors or eigenvector symmetry assumptions enter.

In the rotation code, lines 50–69, $u=2^{46}h+\ell$ and each limb action is below $480\cdot 2^{46}$. The signed test is the high digit of $1759u-10Mu$ with floor carry from the low digit. The remainder handles equality. The final ratio uses Python integers. The [recorded ceiling](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/v10.log) of $175.89689197$ implies $E_{10}>-47.950$.

## Physical letters and exchange

For [short_rings.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/short_rings.py), lines 18–89, and [magnetic.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/magnetic.py), lines 13–83, take unit magnetic tensors $Y_{ij}^{s,m}$ with row $q+m$, column $q$. Raising fixes the positive highest entries by the ratios of squared ladder elements. Lowering subtracts the right action evaluated at $q-1$. The exchange half-turn gives $(Y_{ij}^{s,m})^\dagger=(-1)^{i+j+m}Y_{ji}^{s,-m}$. The [D111 tensor](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/p111_36.json) has virtual dimension 111. Extending the blocks by $b_{ji}=(-1)^{i+j}b_{ij}^{\mathsf T}$ cancels $(-1)^{i+j}$ in $(A_m)_ {ij}=2^{-48}b_{ij}\otimes Y_{ij}^{2,m}/\sqrt5$. Thus $A_m^\dagger=(-1)^m A_{-m}$.

In $A_hY_{kl}^{s,s}A_h^\dagger$ the input column $q$ becomes $q+h$ and the row becomes $q+s+h$. These are the arguments in `channel`. For signed squares $x|x|$ the addition routine checks exact rational square roots of the cross products and takes the larger term's sign. The channel uses $1/25$ for the two letters and $2^{-192}$ for the squared integer scale. The code sums input orientations with phase $\sigma(-1)^{k+l-s}$ and multiplies the amplitude by $\sqrt{d_{\rm out}/d_{\rm in}}$ for orbit sizes $d$. Indeed all normalized output orientations contribute equally after their phases. Singletons require $\sigma=(-1)^s$. The 21 parity blocks carry multiplicity $2s+1$ and exhaust $111^2$ dimensions.

**Normalization.** Only the endpoint *numerator* equals one. Before unit normalization the entry at $q=-j$ is $1/\sqrt{\binom{2i}{i+s-j}}$, for instance $1/\sqrt2$ at $i=j=s=1$. The output binomial denominator cancels when extracting the coefficient of this highest vector. The calculation takes a full magnetic inner product.

## Repeated, shared and separated bonds

With $\Phi_O(X)=\sum_{u,v}O_{vu}A_uXA_v^\dagger$, commuting left spin $L_a$ through each ket letter gives $[L_a,\Phi_O]=\Phi_{O(S_{\rm tot}^a)^{\mathsf T}}$. For $T=\Phi_I$, $R_aX=-XJ_a$, $D_a=(L_a-R_a)/2$ and $F_a=[D_a,T]$, the commutator $[D_a,F_b]$ averages the two orders of the single-site spins. This follows by subtracting $[[L_a,L_b],T]/2$ from $[L_a,[L_b,T]]$. Transposition preserves the physical anticommutator.

The odd generator has same-spin factor $[i(i+1)-j(j+1)]/[2s(s+1)]$ for $s>0$. The adjacent factor is negative by $[L_z,L_-+R_-]=-L_-$. Its square follows from the $L^2$ recurrence in [the magnetic derivation, Section 3](magnetic.md), with denominator $4w^2(4w^2-1)$ for $w=\max(s,t)\ge1$. Reversing the representative flips the same-spin sign and preserves the adjacent sign, exactly compensated by the two opposite-parity phases. Denote the resulting links by $J_{st}$, suppressing parity. The contraction out of $s$ has weights $f(s,s-1)=s(2s-1)$, $f(s,s)=s(s+1)$ and $f(s,s+1)=(s+1)(2s+3)$ from one diagonal and two half-weight ladders.

In `short_rings.py` lines 90–125, $G_{st}=J_{st}T_t-T_sJ_{st}$ gives the unshifted bond $H_s=\sum_t f(s,t)G_{st}G_{ts}$. For a repeat, applying the two-site Casimir to $H$ gives

$$
 V_0=C'H+HC'-\sum_aD_aHD_a,\qquad C'=\tfrac12\sum_aD_a^2-3I.
$$

For a shared site the undoubled expression is $\sum_{a,b}F_a[D_a,F_b]F_b$. Its first part in spin $s$ is $\sum_t f(s,t)G_{st}J_{ts}H_s$. The subtracted product is $G_{st}G_{tu}J_{uv}G_{vs}$ times the magnetic coefficient $\chi(s,t,u,v)$, summed over intermediate sectors. Reading right to left, the magnetic changes are $-\beta,-\alpha,\beta,\alpha$. The loop takes the signed root of the product of all four signed squares before applying the two ladder weights. For instance $\chi(1,0,1,1)$ at $m=1$ has only $(\alpha,\beta)=(1,0),(1,1)$, each contributing $-1$. This agrees with $\chi(0,1,1,1)=-6$ after multiplying by the starting spin dimension and cyclically rotating. Adding the transpose gives the full shared term $W_0$ because the exact undoubled expression is self-adjoint.

The centered arrays are $B=H+KT^2$, $V=V_0+K(H+B)$ and $W=W_0+2K(HT+TH)+2K^2T^3$. Lines 126–160 use $n$ choices for the first bond, one repeat, two shared orders, and $n-3$ separated placements. Pairing $B$ with $\partial_B T^{n-3}$ counts each separation once. For exponent $k$ and $a=\lfloor k/2\rfloor$ the two transpose pieces cover $0,\ldots,a-1$ and $k-a,\ldots,k-1$. The extra odd middle term counts the opposite bond once.

## Integer errors and the outgoing density

In [short_box.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/short_box.py) let $b=2^{22}$ and $U=b^4$. In `carry`, discarded digits 5 through 8 need no mask. Each has already contributed its floor quotient to the next higher digit. Masking digits 1 through 4 implements Euclidean remainders even for negative entries, so truncation costs less than $1/U$ per entry. The script enforces dimension at most 256 and integer rescalings of magnitude at most $2^{20}$. The convolution bound $5\cdot256b^2<2^{55}$ allows incoming carries below $2^{34}$ by induction. A whole digit dot or upward-scaled squared norm costs at most $256^2b^2=2^{60}$. Powers of $b$ multiply the resulting Python integers.

The center norm bound uses $(|bd_0+d_1|+1)/b$, rounded upward again before squaring. For radii $e_X,e_Y$ and center norm bounds $N_X,N_Y$ in grid units the bilinear error before truncation is bounded in the same units by

$$
 \left\lceil (e_XN_Y+e_YN_X+e_Xe_Y)/U\right\rceil .
$$

Each new truncation adds the ceiling of the square root of the number of affected entries. Distinct source and destination indices justify both the sparse scatter and the maximum weight bound. Initial radical errors cost at most two units per transfer entry and one per link. The exact center dot already has denominator $U^2$. The trace uses $\lceil\sqrt d\rceil e_X$ for a block of size $d$ and scales both endpoints by $U$ to match.

[endpoint.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/relay2/endpoint.py), lines 65–90, reads the [raw moments](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/short_rings.json) over $2^{176}$. For norm $Z$, shifted first moment $M$ and second moment $R$, it maximizes $P(y)=R-(2y+2/n)M+y(y+2/n)Z$ separately by coefficient sign. The full gap implies $P(x_n)\ge0$. Strict negativity at the incoming and outgoing endpoints excludes that interval by convexity. Starting at density $K-4.795$, the [accepted log](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/relay194/logs/middle164.log) lists ten short pairs of positive margins. At 38 they are $48773454$ and $3509405$ in units of $10^{-12}$. The incoming value at 40 is $40(-0.083400)/38$.

As a separate check, `short_rings.py` lines 162–187 use $M_-/Z_-$ and $M_+/Z_+$ for a wholly negative first moment, then $R_{+}/Z_{-}-(M_{+}/Z_{+})^2$ for the upper variance. The root rounds down, and the strict incoming comparison selects the lower branch. Its [logged](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/d111.log) stronger total floor $-316285879701591/3800000000000000$ is unnecessary. [verify.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/verify.py) reads a logged ten-site ceiling and compares the two records for the trial of bond dimension 111. A fresh verification of the positive vector and contractions requires executing the underlying programs.
