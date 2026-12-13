# Intermediate rings from 40 through 164

The trial here has bond dimension 988. The [short-ring bound](short-rings.md) supplies the starting energy.

The model is the zero-field spin-two ring with one nearest-neighbor isotropic bilinear bond per site and $J>0$. Put $G_n=H_n/J+nKI$, $K=4.76124821542906$ exactly, and $x_n=\min\mathrm{spec}(G_n)$. The inputs from other steps are the full first gap $\Delta_n/J\ge 2/n$, monotonicity of $x_n/n$ at even lengths, and $x_{38}>-0.0834$. With the archived measurements the conclusion is

$$
x_{164}>-0.006068,\qquad x_{164}/164>-37/10^6,\qquad x_{224}>-0.008288.
$$

## Which calculation supplies the signs

The [endpoint transcript](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/relay194/logs/middle164.log), lines 14–35, gives two strictly positive integer margins at each of 21 lengths. For a periodic trial $\psi$ the polynomial is

$$
P(y)=\langle\psi,(G_n-yI)(G_n-(y+2/n)I)\psi\rangle.
$$

Spectral calculus gives $P(x_n)\ge0$. The leading coefficient is positive by the norm interval. The incoming value is $n$ times the last lower density. Strict negativity there and at the larger outgoing value excludes that entire closed interval. This argument permits unequal steps. The final step goes from 146 directly to 164. The incoming and outgoing upper bounds on $P$ are at most $-4207293\cdot10^{-12}$ and $-296980\cdot10^{-12}$.

Use `--records results/relay194/workers/relay2/records --terminal 164` from the primary computation directory with [endpoint.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/relay2/endpoint.py). Its default terminal length at line 200 is 158. The comparison uses the caps $9,81,162$. For the tighter bounds used in the separate 146-site check, see [local insertions](insertions.md).

## Transfer and contact checks

The physical amplitudes are $\mathrm{Tr}(A_{m_1}\cdots A_{m_n})$ in the [magnetic basis](magnetic.md). A real unit highest tensor on $\mathrm{Hom}(V_j,V_i)$ has positive entries on its supported diagonal. The raising commutator fixes their consecutive ratio and lowering fixes every other component. In [magnetic.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/magnetic.py), lines 13–54, addition of signed squares checks each cross radical exactly. Two letters contribute $1/5$ before squaring, hence the divisor 25. The comment in [angular.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/relay2/angular.py) at line 59 uses the equivalent Clebsch–Gordan normalization. Applying that factor again would be wrong.

The letter identity $A_m^\dagger=(-1)^m A_{-m}$ makes $T$ self-adjoint. The folded basis has one relative sign $\sigma(-1)^{i+j-s}$ per two-element orbit. A singleton survives only for $\sigma=(-1)^s$. Lines 72–139 of angular.py and lines 47–62 of endpoint.py implement the orbit and fixed-point counts independently. With magnetic multiplicity $2s+1$ the 37 nonempty sectors exhaust $988^2$. The [pilot](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/relay194/logs/rpilot.log) accounts for $(0,+)$ skipped in [batch zero](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/relay194/logs/re0.log). The [last spin range](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/relay194/logs/re6.log) includes one retained negative mode at $(7,-)$ and all 22 sectors with zero retained columns. The latter still require both signed compression tests and full complementary trace bounds.

Let $J_a$ be a virtual spin generator. For $D_aX=(J_aX+XJ_a)/2$, write $F_a=[D_a,T]$, $C'=(\sum_aD_a^2-6I)/2$, $H=\Phi_h$ for $h=\mathbf S_1\cdot\mathbf S_2$. On a scalar insertion, multiplying by $h$ via the two-site Casimir acts by $X\mapsto C'X+XC'-\sum_aD_aXD_a$. Applied to $T^2$ it gives $H$, and applied again it gives $\Phi_{h^2}$. The diagonal of $C'$ has numerator $2i(i+1)+2j(j+1)-s(s+1)-24$ over 8. This numerator lies in $[-24,336]$, safe before the shift by 53. The reduced vector element at equal spins comes from dotting with the total generator. For adjacent spins the highest-state lowering bracket fixes its negative sign, and the $L^2$ recurrence in [the magnetic derivation](magnetic.md) §3 gives the square used by `js`. Opposite parities compensate the exchange phase on each nonzero link.

For the shared bond the central commutator $[D_a,F_b]$ averages the two orders. Expanding $2\sum_{a,b}F_a[D_a,F_b]F_b$, using $F_a^\dagger=-F_a$ and the self-adjointness of $F_bD_aF_b$, gives the two terms in half the real diagonal on $x$,

$$
-\mathrm{Re}\left\langle\sum_a D_aF_ax,Hx\right\rangle
-\mathrm{Re}\sum_{a,b}\langle D_aF_bx,F_bF_ax\rangle .
$$

Lines 181–224 of angular.py contract both minus signs. The crossed path from the ket goes through the loop's fourth spin argument, then the third. Its two transverse contractions each carry weight $1/2$. The centered shared term adds $4K\langle Tx,Hx\rangle+2K^2\langle Tx,T^2x\rangle$ for a real column. For a fixed first bond this accounts for both neighbors. One repeated and $n-3$ separated positions exhaust the count. The repeated physical bond and the square of the centered insertion have distinct roles.

## Precision and integer ranges

* The angular numerator uses Python integers. Each of at most four terms has two multiplicity coefficients of modulus below 2. Truncating the angular coefficient at 90 bits and rounding the result after shifting by 124 bits costs less than $16\cdot2^{-90}+2^{-63}<2^{-62}$ per entry. The sparse links use $2^{-58}$ error per entry. Both index lists are injective.
* In [balls.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/relay2/balls.py), lines 38–111, put $S=2^{62}$. A panel norm rounds absolute values up to at most $2^{21}$ on a scaled grid. With at most $2^{20}$ entries the squared sum fits below $2^{63}$. The total is converted to Python integers before rescaling. Balanced radix $2^{21}$ gives five evaluation products with absolute dot sum below $7500\cdot49(2^{20}+1)^2<2^{59}$. Each single digit-pair convolution is below $2^{53}$, so the interpolation numerator for the cubic coefficient is below $86\cdot2^{53}$. For extra shift $j$ the leading term has modulus below $2^{62}$, and the other term below $2^{56}$. Nested floors are exact for negative entries too.
* The [compiled product](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/intdot.cpp), lines 17–69, uses signed low 32-bit operands per 64-bit lane. A partially filled 24-column row is padded with zeros. The accumulator is initialized on the first depth tile and reloaded on subsequent tiles. The [wrapper](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/intdot.py), lines 27–38, matches the stride, makes both inputs contiguous and handles empty shapes. The [arithmetic test log](records/ktest.log) lists the same kernel digests as the pilot and eight matrix logs.
* Ball radii always use units $1/S$, including when a center has a positive exponent. Right alignment, renormalization and product floors each pay a grid unit per affected entry via the square-root count. In row scaling the multiplier's maximum bounds the old column error. The multiplier error acts on the whole central rectangle and is charged its Frobenius norm. The additive reserve covers two signed floors. The scalar conversions with outward error at lines 187–196 use exponents well below 62. Here each magnetic component has magnitude below 40 by the explicit ladder factors for spins through 18, so even the four-component loop is bounded by $4\cdot40^4$.

## Polar decomposition and complementary spectrum

For exact dyadic proposals $Y,\Lambda$, let $Y=PL$, $P^{\top}P=I$, $Q=I-PP^{\top}$, $R=TY-Y\Lambda$, $E=P^{\top}TP-\Lambda$. For the checked $\Vert Y^{\top}Y-I\Vert_F\le g<10^{-10}$ we have $\lambda_{\min}(L)\ge\sqrt{1-g}$. The identities

$$
EL+LE=P^{\top}R+R^{\top}P,\qquad QTPL=QR
$$

give $(1-g)\Vert E\Vert_F^2\le\Vert P^{\top}R\Vert_F^2$ and $(1-g)\Vert QTP\Vert_F^2\le\Vert QR\Vert_F^2$. Thus for $A=P\Lambda P^{\top}+QTQ$ the two off-diagonal blocks together give $\Vert T-A\Vert_F\le1.415\Vert R\Vert_F$. Singular values give $\Vert P-Y\Vert_F\le0.501g$. No spacing within $\Lambda$ is required.

[Matrix measurement](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/relay2/matrix.py), lines 62–119 and 127–167, uses exact $Y$ for the first transfer test. The prior Gram check allows $\Vert Y\Vert\le1.001$. Consequently the term requiring a bound on $\Vert T\Vert$ at balls.py line 224 vanishes at this first test. The remaining checks can be ordered after all 37 ordinary tests.

The signed witnesses use grid $2^{-51}$, with identity numerator $371\cdot 2^{41}$. Both the rounded transfer and triangular Gram square are doubled. Each rectangular cross product enters once. Row testing is safe since $7500\cdot2^{50}<2^{63}$ and the subsequent absolute dot bound is $2^{51}$. The lower triangles are explicitly defined before testing. Twice the squared cost of each row panel through its last column covers every symmetric entry. The resulting bound is rounded upward in $2^{-50}$ units. Restriction to $Q$ kills the exact low-rank subtraction. With $j=1500/2^{26}$ the remaining allowance satisfies

$$
371/1024+0.001+7500(2^{-62}+2^{-51})+j(2.002+j)<0.364=q.
$$

Thus $\Vert A\Vert\le1$ and $\Vert T\Vert\le1+10^{-10}$ globally. For polar decompositions $X=U|X|$, $Y=V|Y|$ in the full virtual space, factor the insertion pairing into the families $|Y|^{1/2}V^\dagger A_uU|X|^{1/2}$ and $|Y|^{1/2}A_v|X|^{1/2}$. Each sum of squared norms is bounded by $\Vert Y\Vert_F\Vert T^k\Vert\Vert X\Vert_F$. This proves the physical insertion bound by Cauchy–Schwarz. Since $\Vert h+KI\Vert<8.8$, the three coarse caps follow.

## Perturbation and mixed traces

Let $k=n-4$, $\delta\ge\Vert T-A\Vert_F$ and $f\ge\Vert T\Vert_F^2$. In the one-insertion derivative the weighted arithmetic mean bounds $|\lambda_i|^{2a}|\lambda_j|^{2b}$ by the average with weights $a,b$ of the two powers of order $2(a+b)$. Summing by rows and columns gives the single-insertion bound in endpoint.py lines 171–180. For separated pairs a first variation leaves three runs of total length $k-1$. A run of length at least $\lceil(k-1)/3\rceil$ neighbors a centered insertion $B$. Its Frobenius cost uses the measured diagonal of $B^2$ corrected by the polar error, plus the complementary trace bound. For terms with at least two changes, take two errors in Frobenius norm. The binomial tail is at most $k(k-1)\delta^2$ when $k\delta<1/2$. There are $k+1$ words.

For $|x|>c=0.42$ and complementary $|y|\le q$, dropping $-y^{k+1}$ from the divided-difference numerator costs at most $q^{k+1}/(c-q)$. On the complement set $G=xI-QTQ$, $a=QZ_i$, $u=QBP_i$. Completing the quadratic gives

$$
u^{\top}G^{-1}u-2u^{\top}a+a^{\top}Ga
=(u-Ga)^{\top}G^{-1}(u-Ga).
$$

For either sign of $x$ the absolute remainder uses $\Vert G^{-1}\Vert\le1/(c-q)$. Projection kills the entire $Y$ correction in the measured dual residual. Replacing $Z$ with $QZ$ after projection costs at most $\delta\Vert(I-Q)Z\Vert_F$. The quadratic portion of the measured center uses $\Vert xI-T\Vert\le2+10^{-10}$ twice, explaining 4.01 in line 132. Both mixed orientations are included. Small retained modes use the geometric sum and the pure complement uses $f q^{k-2}$ times the word count and $\Vert B\Vert^2$.

Finally, line 145 forms powers of degree $k+1$ on integer centers. The two-site terms require an additional eigenvalue numerator and $S$, the shared and mixed terms $S^2$, and the two retained insertions $S^2$ times an integral quotient of degree $k$. This puts all centers over $S^n$. The exact equal-mode branch is the derivative. The error radii round upward before summation over magnetic multiplicities. The coefficient signs at lines 65–77 select the maximizing ends of the three raw intervals.

## Reproduction boundary

[Scalar replay](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/verify.py), lines 49–63, compares four producer source digests, the tensor, proposal labels and record digests against the logs. It does not check the separate `intdot` digests automatically. The [clean rebuild](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/rebuild.py), lines 152–158 and 183–184, regenerates proposals and measurements and explicitly chooses 164. Replaying the scalar signs alone assumes the measured bounds are genuine.
