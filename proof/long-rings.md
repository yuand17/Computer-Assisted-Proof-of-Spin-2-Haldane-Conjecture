# Long-ring moments, energy tests and the limiting trial slope

The 224- and 312-site tests use the same trial. The code also evaluates a 336-site test as a cross-check. The final slope supplies the 2496-site inequality.

Use the periodic spin-two chain $H_n=\sum_i\mathbf S_i\cdot\mathbf S_{i+1}$ at $J=1$, even $n\ge4$. Write $X=H_n+n\kappa I$, $A=H_n+nK I$, $x_n=\min\mathrm{spec}(A)$, with $\kappa=4.76124819623059$ and $K=4.76124821542906$ exactly. The physical implication uses the independent full first-gap bound $2/n$ at 224, 312 and 336, nondecreasing $x_n/n$ on even rings, and $x_{164}/164\ge-0.000037$.

## What the matrix checks must supply

All inputs refer to the same gauged periodic tensor of dimension 1573 and its orthonormal angular and parity coordinates. We use the [ordinary records](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/primary/workers/energy/integer_blocks.json), [response records](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/primary/workers/energy/integer4.json) and [local checks](arithmetic.md) as follows.

* For each ordinary block $T$ take its Frobenius upper bound, the column bounds on $\Vert U^{\ast}U-I\Vert_F,\Vert TU-U\Lambda\Vert_F,\Vert T^{\ast}U-U\Lambda\Vert_F$, and the bounds on the approximation error $e_M$ of $T-UV^{\ast}$ and its Gram residual $e_G$ in the dense test. With $P=UU^+$, $Q=I-P$, compression kills $UV^{\ast}$. Dropping the positive Gram correction gives $\Vert QTQ\Vert\le e_M+\sqrt{2^{-52}\lceil 2^{52}(0.844)^2\rceil+e_G}$. Lines 153–174 of recheck.py use the correct $2^{-26}\sqrt{nk}\ \Vert V\Vert_F$ column error for a block with $n$ rows and $k$ columns.
* For each root take norms of the three left and three right columns, the order-zero through order-two residual bounds for the **nominal** polynomial, and the measured pairing intervals. These must apply to the same columns throughout each record. Identity and ordinary pairings include their digit errors. For each insertion the frozen physical operator has Frobenius error at most $2^{-81}$, charged separately below. Hashes and coverage checks cannot establish these inequalities.
* Use the three full-space local cone comparisons with their leg errors. For a positive insertion $\Phi$, the order inequality $\Phi^{\ast}\Phi(W)\le b^2W$, $W>0$, bounds its induced Hilbert–Schmidt norm by $b$ by iterating on a maximal Hermitian eigenmatrix bounded between $\pm cW$. The inflated bounds for $T,\Phi_{|Y|},\Phi_{Y^2}$ are $1.011,1.041,4.201$ for a shifted bond $Y=h+\kappa I$.

## Cyclic counting and root separation

For the periodic trial $\psi_n(a)=\mathrm{Tr}(A_{a_1}\cdots A_{a_n})$, vectorization gives $\Vert\psi_n\Vert^2=\mathrm{Tr}\ T^n$ on the full virtual matrix space. Let $Q_{\ell k}$ insert the sum of all ordered words of $k$ bonds hitting precisely a specified run of $\ell$ bonds, divided by $k!$. For a word of length $k\le4$ on $n>8$ sites there is a free site. Marked bonds have unique maximal runs on the labelled cycle. A single separating unmarked bond already makes their site supports disjoint. For fixed internal orders of lengths $k_a$, the $k!/\prod_a k_a!$ interleavings cancel the global factorial to leave the local divisors. The companion trace assigns a delay of $\ell$ immediately after each run start and decrements it uniquely until zero. Reading across the seam changes only the starting delay. Even a placement invariant under a rotation gives just one assignment for the fixed site labels. Consequently the weighted companion trace at degree $k$ is $m_k/k!$ for $m_k=\langle\psi_n,X^k\psi_n\rangle$. No factor for a choice of origin is needed.

The real symmetric sum of words preserves the angular and parity blocks by rotation covariance and reversal. The magnetic weight is $2s+1$ for each parity. Lines 274–302 count every unordered pair once in each parity and each fixed pair only for parity $(-1)^s$. For the insertion norm, absorbing the two outer factors in opposite polar families and applying Cauchy–Schwarz gives the geometric mean of their squared-insertion norms, each at most $4.201(1.011)^{\ell-1}$. The remaining factors cost $9^{k-2}$. Multiplying by the number of onto words divided by $k!$ gives the constants $C_{\ell k}$ on lines 40–46. The single bond uses $|Y|^{1/2}$ on both sides of its sign. Identity outer factors give transfer error at most $(1.011)^5 2^{-81}<\tau=10^{-23}$ per table.

The companion determinant off zero is $z^{4d}\det(zI-T-E)$ in block dimension $d$, with $E=\sum_{\ell,k}z^{-\ell}t^kQ_{\ell k}$. Follow $T-(1-u)(TU-U\Lambda)U^+$ for $0\le u\le1$. The initial operator is block triangular with diagonal blocks $U\Lambda U^+$ on $P$ and $QTQ$ on $Q$. The corrected column has perturbation at most $\epsilon=1.03\cdot10^{-8}$, the other off-diagonal has norm at most $c=0.0093$, and the condition number on the column range is bounded by $\rho=1.052$. For $q=0.845$, radial lower bound $r>q$, $v=1/(r-q)$ and nearest center distance $d_0$, the Schur perturbation costs $\epsilon(1+cv)$. Thus $d_0>e=\rho\epsilon(1+cv)$ suffices throughout. Lines 177–208 check this on both types of circles. The individual disks are pairwise disjoint within a block. Even where one intersects the common circle its unique root stays outside by continuity along the same path. Conjugation forces reality in each disk. This exhausts the 38 exterior labels. Simplicity is only needed within each block.

## Interior, including defective roots

On the common circle expand $\log\det(I-RE)$ at $t=0$, $R=(zI-T)^{-1}$. The series converges uniformly there for small $t$. Integration by parts removes its $z$ derivative and cancels the minus sign. At order $k>0$ each ordered list of $j$ insertions with total delay $L$ thus carries $nk!/j$ and integrand power $z^{n-1-L}$. The delay determinant contributes zero for $n>0$. There is no choice of logarithm in the interior.

For $R_0=Q(zI-QTQ)^{-1}Q$ the pure product selects $u=n-j-L$ powers of $QTQ$ in $\binom{u+j-1}{j-1}$ distributions. Split the cyclic trace at two of those powers, even if consecutive. Hilbert–Schmidt Cauchy–Schwarz costs $\Vert T\Vert_F^2q^{u-2}$ before insertion norms. All lengths here have $u\ge2$. With no centers this is the entire bound.

Put $u_i=|z-a_i|^{-1}$ for center $a_i$, $M=\max_i u_i$, $\delta=\min_i|r-|a_i||$, and

$$
 \sigma=\sqrt{(1+\epsilon^2v^2)(1+c^2v^2)}\ \rho\delta/(\delta-e).
$$

The Schur factorization gives $\Vert R-R_0\Vert_1\le\sigma\sum_i u_i$ and $\Vert R\Vert\le v+\sigma M$ since $d_0/(d_0-e)$ decreases with $d_0$. Telescope one trace-norm difference at a time. In $\sum_{a=0}^{j-1}(v+\sigma M)^a v^{j-1-a}$ the coefficient of $(\sigma M)^h$ is $\binom j{h+1}v^{j-1-h}$. Cauchy–Schwarz bounds the mean of $(\sum_i u_i)M^h$ by $(\sum_i\sqrt{\langle u_i^2\rangle})\sqrt{\sum_i\langle u_i^{2h}\rangle}$ for $h>0$, replacing the last factor by one for $h=0$. Squaring the reciprocal binomial series and keeping equal frequencies gives, with $A'=r^2$, $B=a_i^2$ and $\eta=|A'-B|$,

$$
 \langle u_i^2\rangle=\eta^{-1},\quad
 \langle u_i^4\rangle=(A'+B)\eta^{-3},\quad
 \langle u_i^6\rangle=((A')^2+4A'B+B^2)\eta^{-5}.
$$

These cover $h\le3$. Lines 231–249 and 316–330 use exactly these averages, $r^{n-L}$ from the contour measure and $r^{n+1}$ at order zero. The weighted squared Frobenius sum enters once per pure product.

## Exterior, including nonorthogonal projections

At a simple ordinary root $\lambda_0$ use its exact projection $\Pi$. Let $a$ be the measured nominal constant at distance $h$ from the disk center, $s$ its radius and $M$ the circle resolvent upper bound. Integrating $R(z)(T-aI)/(z-a)$ gives $\Pi-I$. Thus the right and left complementary norms are bounded by $d_x=sMr_x/(s-h)$ and $d_y=sMr_y/(s-h)$ for residuals $r_x,r_y$. Idempotence gives

$$
 |y^\mathsf T x-d_{\ast}|\le d_xd_y,\qquad d_{\ast}=y^\mathsf T\Pi x.
$$

In the projected scalar residual, commuting $T-aI$ past $I-\Pi$ gives the smaller of $d_y r_x,d_x r_y$ as correction cost. The two one-sided quotients also hold by $\Vert\Pi x\Vert\ge y^\mathsf T x/\Vert y\Vert-d_x$ and its transpose. Lines 356–374 test positivity and $h+b<s$ for the resulting displacement bound $b$. With $D=T+E-zI$, $G=D+\Pi$, the ordinary inverse of $G$ equals $\Pi$ minus the reduced resolvent. Integrating $R(z)/(z-\lambda_0)$ drops the double pole and bounds the latter by $sM/(s-h-b)$.

For arbitrary quadratic column proposals $X(t),Y(t)$ with constants $x,y$, use $F=Y^\mathsf T(D-DG^{-1}D)X$. Its middle matrix is $\Pi-\Pi G^{-1}\Pi$. At the true nearby root, $\det(I-G^{-1}\Pi)=0$ implies $\mathrm{Tr}(G^{-1}\Pi)=1$ by rank one, hence $F=0$. At zero $F_z=-d_{\ast}$ since $D_z=-I$. If $p$ contains the true lower coefficients and a provisional $p_m$, expansion at the root gives

$$
 \lambda_m=p_m+[t^m]F(p(t),t)/d_{\ast}.
$$

In particular the nominal coefficients are free proposals. Lines 377–461 choose the recorded ones at orders one and two and zero thereafter. For nominal series $\widehat p=a+bt+ct^2$, the first two positive coefficients of $D$ are $Q_{11}/a-bI$ and $Q_{12}/a+Q_{22}/a^2-bQ_{11}/a^2-cI$. These match [measure6.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/measure6.py), lines 20–27 and 50–104. The code charges each inverse coefficient change from $\widehat w$ to $w$ by $C_{\ell k}|w-\widehat w|+\tau|\widehat w|$ in addition to the diagonal change. It separately widens measured insertion pairings by $\tau\Vert y_i\Vert\Vert x_j\Vert$ and bounds missing ones by $C_{\ell k}\Vert y_i\Vert\Vert x_j\Vert$. For the inverse correction, each ordered composition with $b$ parts carries $b+1$ constant inverses, including one for the empty composition. Thus both residual series and all inverse orders enter. Lines 333–353 require every pairing through degree four on the 13 signed labels and all base pairings on the other 25. The power recurrence follows from $z(z^N)'=Nz'z^N$ for either sign of $N$. Interval reciprocals require constant sign and dyadic rounding is outward. Lines 464–471 restore the factor $k!(2s+1)$ on each exterior coefficient and add the symmetric interior error once.

## Independent endpoint check

From the [integrated transcript](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/quickfinal.log), lines 13–32, set $W_j=m_j-2t m_{j+1}+t^2m_{j+2}$ for the unnormalized $X$ moments, dropping zero terms. Use $a=n(K-\kappa)-y$, $b=2/n-2a$, $d=10^6a(2/n-a)$. For $\phi=(1-tX)\psi_n$ let $B(y)$ denote the unnormalized expectation of $(A-yI)(A-(y+2/n)I)$ in $\phi$. Then

$$
 10^6 B(y)=10^6W_2+b(-10^6W_1)-dW_0.
$$

The following outward bounds suffice. Each of the last two columns applies at **both** endpoints except for the two separate rows at 224.

| $n$ | $t$ | $y$ | $W_0>$ | $-10^6W_1$ | $10^6W_2<$ | $b<$ | $d>$ |
|---:|---:|---|---:|---|---:|---:|---:|
| 224 | 0 | $-0.008288$ | 1.0175 | $(598,599)$ | 6.466 | $-0.0076$ | 5 |
| 224 | 0 | $-0.00132$ | 1.0175 | $(598,599)$ | 6.466 | 0.006281 | 10.06 |
| 312 | 0.0612 | $-312(0.00132)/224,\ -0.000261$ | 1.0021 | $(89,89.55)$ | 1.1165 | 0.005877 | 1.64 |
| 336 | 0.0612 | $-0.00198,\ -0.000255$ | 1.001 | $(55,56.2)$ | 1.182 | 0.00543 | 1.487 |

For example at 312, $10^6W_2<8.110118-0.1224(114.443)+0.00374544(1872.608)<1.1165$, giving $10^6B<1.1165+0.005877(89.55)-1.64(1.0021)<0$. The other rows also give negative uppers, using 598 in the first row. Convexity on each interval and $B(x_n)\ge0$ by the physical gap exclude that entire interval. Density monotonicity supplies the left endpoint from 164 and then independently from 224 at both larger lengths. Thus $x_{224}>-0.00132$, $x_{312}>-0.000261$ and $x_{336}>-0.000255$.

[verify.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/verify.py), lines 82–93 and 127–130, passes $-6068/(164\cdot10^6)$ exactly. Lines 46–74 of [long_signs.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/long_signs.py) implement these tests.

Finally the simple spin-zero positive-parity root $\lambda_0>0.999$ has multiplicity one. Every other modulus and common radius is smaller than $0.999$. Interior and remaining exterior contributions at orders zero and one are bounded by a polynomial in $n$ times $0.999^n$. Dividing the first moment by $n$ times the norm squared gives limiting shifted density $\lambda_1/\lambda_0+K-\kappa<-10^{-14}$ by lines 60–67 and the transcript. Eventual nonvanishing suffices. Comparison with arbitrarily long even rings by the variational principle and density monotonicity yields $x_n<0$ at every even length, including 2496.
