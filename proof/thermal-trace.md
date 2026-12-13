# Eight-site twists and the pressure at 224 sites

The five twists of an eight-site ring bound the scalar part of the spatial spectrum. We combine that estimate with [three bounds from a single auxiliary trial](auxiliary.md) and control the remaining winding sectors separately.

Take the zero-field, periodic spin-two chain with unit antiferromagnetic bilinear exchange. Write $H_n(\theta)$ for a twist on the closing bond multiplying the term raising its left spin by $e^{i\theta}$ and its reverse by $e^{-i\theta}$. Throughout this note $K=4.76124821542906$ exactly, $F_n(8,\theta)=\mathrm{Tr}\ e^{-8(H_n(\theta)+nKI)}$ and $F_n(8)=F_n(8,0)$.

## Magnetic blocks and the count below the cut

Follow [one_width.py, lines 34–103](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/pressure2/one_width.py) with `--physical` into [small_seams.py, lines 22–49](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/pressure2/small_seams.py) and [audit_eight.py, lines 37–245](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/audit_eight.py). This route uses `choose`, `matrix`, `rank_bound` and `check_low`. It bypasses the older high-charge guards in `spectrum`. The [neutral](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/sources/eight_m0.txt) and [charge-one](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/sources/eight_m1.txt) files propose intervals and dimensions. Their earlier matrix margins play no role.

On eight sites use digits $x_i=m_i+2$. The sublattice sign makes hops negative and a sitewise axial rotation spreads the angle $2\pi h/30$ equally. A source orbit of period $d_x$ contributes at momentum $k$ precisely when $8$ divides $kd_x$. For a hop raising digit $a$ and lowering its neighbor $b$ at relative site $s=\pm1$, let the target be translate $\ell$ of a representative of period $d_z$. Its matrix contribution is

$$
 -\sqrt{\frac{(4-a)(a+1)b(5-b)d_x}{4d_z}}\enspace
 \exp\left(\frac{2\pi i(sh+30k\ell)}{240}\right).
$$

The $d_x$ translated source terms cancel the two normalization factors down to $\sqrt{d_x/d_z}$. Projection conjugates the target Fourier coefficient. Orbits ineligible at this $k$ are absent. Complex conjugation followed by digit reversal $a\mapsto4-a$ preserves the Hamiltonian and exchanges $(m,k)$ with $(-m,-k)$. Neutral momenta $0,4$ count once and $1,2,3$ twice. All eight momenta in charge one are doubled for both signs. The single-charge dimensions are $38165,37080$, from degrees $16,17$ of $(1+x+\cdots+x^4)^8$. The [physical log](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/singlephys.log) covers 25 neutral and 32 charged blocks, omitting only zero angle among those charge-one tests.

**Rounding.** The wrapper doubles numerator and denominator of the phase. [lyapunov10.py, lines 23–39](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/lyapunov10.py) uses the alternating [arctangent intervals](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/warm6.py) in Machin's identity, quadrant reduction and the degree-31 Taylor polynomials. The angle and Taylor errors together are below $2^{-63}$ before flooring. Each trigonometric component then errs by less than $2\cdot2^{-63}$. The integer square root gives magnitude error below $2^{-63}$ at magnitude at most ten. With $D=2^{29}$ the final $2/D$ grid therefore costs less than $2/D$ per component including these errors. At most 16 outgoing and 128 incoming summands give an operator error at most

$$
 \epsilon=\sqrt{16\cdot128}\ \frac{2\sqrt2}{D}=\frac{128}{D}=2^{-22}.
$$

Exact Hermitian averaging preserves this norm bound.

**Inertia.** Put $t=-35.5$ and $T=t-2^{-20}$. At zero momentum and angle a positive integer vector gives strictly positive row sums after diagonal similarity on the retained principal minor shifted by $t+1/4$. Nonpositive off-diagonals therefore give strict positivity. In any target momentum and angle, extend a vector by zero on missing orbits. In the exact quadratic form each phased negative hop is bounded below by the corresponding reference hop on absolute values, including self-orbit hops. Paying both lattice errors gives the target complementary block $C$ at cut $t$ the bound $C>(1/4-2\epsilon)I>I/5$.

Write the shifted lattice in blocks $A,B,B^{\ast},C$ with $p$ pivot indices. For a proposed solve $X$ let $R=CX-B^{\ast}$, $S=A-BC^{-1}B^{\ast}$ and $W=A-\mathrm{Herm}(BX)$. Direct substitution gives

$$
 S-W=\mathrm{Herm}(X^{\ast}R)-R^{\ast}C^{-1}R,\qquad
 \Vert S-W\Vert\le\eta=\Vert R\Vert_F(\Vert X\Vert_F+5\Vert R\Vert_F).
$$

For $r$ proposed intervals the required positive dimension is $p-r$, vacuous at $p=r$. Rounding $W$ to $W_0$ at scale $Z=2^{23}$ costs at most $p/Z$ in norm even if tied imaginary entries break antisymmetry. With the checked trial columns $V$ and real diagonal $\Lambda$, put $\gamma=\Vert V^{\ast}V-I\Vert_F<10^{-3}$ and $e=\Vert W_0V-V\Lambda\Vert_F$. Expanding $V^{\ast}SV-\Lambda$ bounds its norm by $2e+256\gamma+(1+\gamma)(\eta+p/Z)$. The minimum diagonal of $\Lambda$ exceeds this bound. The two reported lower margins exceed $0.17819062$ and $0.22446257$. Since $V$ has full rank, Schur congruence allows at most $r$ nonpositive eigenvalues of the shifted lattice. The exact block thus has at most $r$ levels through $t-\epsilon>T$.

The wrapper checks the number and shape of proposed eigenvectors before the loop over intervals. For each center the integer residual divided by vector norm plus $\epsilon$ is at most the distance to the nearer endpoint. Disjoint intervals within each block lie strictly below $T$, exhausting that count with multiplicities. Overlap across distinct blocks is harmless.

The signed 64-bit bounds cover intermediate operations. The reference vector uses the measured absolute row sum times its maximum entry. With $Y=Z$, $DY=2^{52}$, the solve residual and Schur numerator cost at most $960DY$ and $896DY$ respectively, with room for the rounding offset. The dense residual costs at most $(2p+1)256Z^2$ with $p\le128$. Each digit product in base $2^{13}$ in the isolation check costs at most $192D\ 2^{22}$. Recombination and squared norm sums use unbounded integers.

## Omitted charges and the angular sum

At zero angle the complete neutral list through $T$ contains three simple levels $a,b,c$ in increasing order. Every spin multiplet contributes once in charge zero and at most once per other charge. The [field comparison, Section 3](ordering.md) gives $E_m\ge E_0+m^2/4$. Indeed reflecting opposite cuts with fields set to zero there cannot raise the mean energy of the two reflected trials. A global minimizing field of least support must therefore vanish, since the mean support drops if a nonzero field is cut. The constant field $2m/8$ gives the stated shift. The [three comparisons](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/pressure2/one_width.py#L86-L93) $a_-+1/4>a_+$, $a_-+1>b_+$ and $a_-+9/4>c_+$ have respective margins $0.249991744$, $0.454420499$ and $0.615889126$. The last comparison uses exhaustion of the neutral list since $a_-+9/4<T$.

For real twists the absolute entries of $32I-H_8(\theta)$ in the signed product basis are bounded by those at zero twist. The power series and trace preserve the resulting upper bound separately for each entire charge. This suffices without any level-by-level comparison. At zero angle budget two extra copies of $b$ and four of $c$. Elsewhere the tested charge-one blocks leave just two optional copies of $c$ from absolute charge two. Each optional copy replaces one tail weight at $T$ by a larger weight. Counting the balance to $5^8$ at $T$ is safe even for an absent copy.

The rational exponential uses degree 160 at absolute argument at most 32, twice the next term for the tail, reciprocal at negative arguments and outward rounding. The five printed upper bounds alone give

$$
 A_8\le\frac{1146133733707}{600000000000}<1.911
$$

with weights $(1,12,20,12,15)/60$ in order $h=0,6,10,12,15$. The slightly smaller logged $1.9102228895$ uses the rational sum before rounding the individual outputs.

## Scalar spectrum and winding

The [history formula, Section 3](spatial.md) uses a real symmetric kernel of merged words in $iS^\alpha$, multiplied here by $e^{-8K}$ per site. The factorial volumes of the two ordered time simplices ensure a Hilbert–Schmidt kernel $L$. Interleaving independent bond histories recovers the exponential series with one rotation of the seam colors. Thus $F_n(8,\theta)=\mathrm{Tr}(L^nU_\theta)$, with integer-spin rotation multiplets on every nonzero eigenspace. Averaging the character increment $2\cos(s\theta)$ gives $-1+\sum_{j\in\lbrace2,3,5\rbrace}\mathbf{1}_{j\mid s}$. The resulting integer multiplicity satisfies

$$
 d_s=1-s+\sum_{j\in\lbrace2,3,5\rbrace}\lfloor s/j\rfloor\ge(s-29)/30>-1
$$

because $\lfloor s/j\rfloor\ge(s-j+1)/j$. Hence $d_s\ge0$ and $d_0=1$. Higher spins such as six survive, so $A_8$ is an upper bound on the scalar eighth moment.

Assume $M_c=e^{-8\cdot4.7612}\langle f,L^cf\rangle$ for a common scalar $f$, with $M_0\le2.06297690$, $M_1\ge2.09653454$, $M_2\le2.13083802$. The positive common factor cancels from the sign. [one_sign.py, lines 22–42](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/pressure2/one_sign.py) uses $H=1.0182$, $y=0.966$ and the upper

$$
 M_2-(H+y)M_1+HyM_0\le-12984843/25000000000000.
$$

Some scalar eigenvalue lies in $(y,H)$ by compact self-adjoint spectral calculus. Retain its eighth power $z$. The remaining eighth powers are nonnegative and sum to at most $1.911-z$. Convexity of $z^{28}+(1.911-z)^{28}$ and $H^8+y^8>1.911$ place the maximum at the upper endpoint $H^8$. This needs no rank assumption on the selected eigenvalue.

At $n=224$ the winding coefficients $q_j$ are nonnegative even powers summed over spin copies with $s\ge |j|$. Thus $q_0-q_1$ is the scalar trace and the rest is $3q_1+2\sum_{j\ge2}q_j$. The finite physical trace is analytic in the seam variable off zero, so evaluation at $e^{nu}$ bounds $e^{nuj}q_j$ above. Distribute the seam by diagonal similarity before taking the Hermitian part. In a unitary triangularization scalar Jensen gives $|\mathrm{Tr}\ e^X|\le\mathrm{Tr}\ e^{\mathrm{Herm}\ X}$. The transverse exchange gains a factor $\cosh u$. Its single-bond norm is $\sqrt{22}$ from the neutral off-diagonals $2,3,3,2$. All other absolute charges have superdiagonal square sums $21,12,4,0$, bounding the squared norms by spectral pairing. Hence

$$
 q_j\le F_n(8)\exp\lbrace n[8\sqrt{22}(\cosh u-1)-uj]\rbrace
 \le F_n(8)(0.9868)^n(0.003)^{j-1},\qquad j\ge1.
$$

Here $u=2/75$, $\cosh u\le(1-u^2/2)^{-1}$ and $\sqrt{22}<4.7$. The checker bounds the first exponential by a reciprocal quadratic and $e^{-224u}$ by reciprocal Taylor summation. Summing the geometric tail and dividing by the positive denominator gives the [signed result](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/onesign.log)

$$
 F_{224}(8)\le
 \frac{H^{224}+(1.911-H^8)^{28}}
 {1-(0.9868)^{224}(3+2\cdot0.003/(1-0.003))}
 \le67.119056810<67.3.
$$

The [scalar replay](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/verify.py) compares the five bounds and their sum to the log. Its pressure input uses neither the preliminary energy check in `one_width.py` nor the older 336-site continuation. Reproducing the spectral count requires the separate physical run.
