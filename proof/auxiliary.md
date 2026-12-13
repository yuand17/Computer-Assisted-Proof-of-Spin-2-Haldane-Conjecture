# An auxiliary trial for the thermal trace

The three one-sided bounds below give a negative quadratic form. The [eight-site calculation](thermal-trace.md) supplies the separate input $A_8<1.911$.

The physical application is the even periodic spin-two chain with unit isotropic nearest-neighbor exchange and zero field. Write $K=4.76124821542906$ and $F_n(8)=\mathrm{Tr}\ e^{-8(H_n+nK I)}$. The dimension 137 belongs to each end of a trial system. No 137-site physical estimate is used.

## From the history trial to the three matrices

The boundary matrices are constructed in [coupling.py, lines 24–160](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/coupling.py). The [input](../verification/research/integer-spin/2026-12-01_yuand17_ad16b1b8/workers/bootstrap/covariant137.json) has 27 copies with spin multiplicities $(4,6,7,6,3,1)$ at $0,\ldots,5$. The scalar $Q$ mixes equal spins only. For target $i$ and source $k$, the real symmetric reduced vector data multiply $Z_{ik}(m)=m$ for equal spins and $\sqrt{\max(i,k)^2-m^2}$ on common weights of adjacent spins.

With $R_i(m)=\sqrt{(i-m)(i+m+1)}$ on allowed moves and zero outside, the commutator $[C^z,S^+]$ gives the unit reduced raising entry

$$
P_{ik}(m)=R_k(m)Z_{ik}(m+1)-R_i(m)Z_{ik}(m).
$$

For $i=k,k+1,k-1$ the entries on allowed moves are $R_k(m)$, $-\sqrt{(k+m+1)(k+m+2)}$, $\sqrt{(k-m)(k-m-1)}$, respectively. They satisfy $[S^+,C^+]=0$ and $[C^+,S^-]=2C^z$. Conjugation with time reversal $|i,m\rangle\mapsto(-1)^{i-m}|i,-m\rangle$ sends $C^z$ to its negative by weight reversal in the diagonal case and by the relative phase in the adjacent case. It sends $C^+$ to $-C^-$. Thus $Q$ and the three Cartesian $\mathrm{i}C^\alpha$ are time-even.

The trace word $f$ with intervening $e^{-uQ}$ is real, invariant under simultaneous color rotations, nonzero on the empty history and square integrable by the factorial simplex volumes. Taking the bra preserves its time order. Each event has two factors of $\mathrm{i}$, giving the negative exchange in the generator. Interleaving the ordered lists covers the Duhamel series once, absolutely convergently by finite matrix norms. The shifted history operator $L$ adds one $K$ per physical word. Consequently

$$
M_c=e^{-8\cdot4.7612}\langle f,L^cf\rangle
=\mathrm{Tr}\ e^{-8[Q_L+Q_R+V_c+(4.7612+cK)I]}.
$$

Here $V_0=\mathbf C_L\cdot\mathbf C_R$ occurs once, $V_1=(\mathbf C_L+\mathbf C_R)\cdot\mathbf S_1$, and $V_2=\mathbf C_L\cdot\mathbf S_1+\mathbf S_1\cdot\mathbf S_2+\mathbf S_2\cdot\mathbf C_R$. In particular the common boundary shift occurs once and both vector legs keep the same convention.

## Coupling, parity and rounding

In `components`, the highest polynomial is $(x_1y_2-y_1x_2)^{i+j-J}x_1^{i-j+J}x_2^{j-i+J}$. The first exponent $r=2i-b$ carries $(-1)^b\binom{i+j-J}{b}$. At weight $t$ the other exponent is $i+j+t-r$, giving both lowering multipliers. Monomial squared norms are inverse binomials, so the rational normalization preceding the square root is exact. The allowed total spins exhaust the product by dimension. A scalar is determined at highest weight. From $(k,l)$ to $(i,j)$ at incoming weights $m,n=J-m$, the three moves in `scalar` have amplitudes

$$
Z_{ik}(m)Z_{jl}(n),\qquad
P_{ik}(m)P_{lj}(n-1)/2,\qquad
P_{ki}(m-1)P_{jl}(n)/2.
$$

These transpose the lowering leg in each move. On a grown side `last` uses the terminal magnetic weight $m-p$ at virtual weight $p$. Each allowed target occurs once upon tensoring with spin one. Thus a single nonzero template entry determines its reduced matrix element. Choosing $m=j$ for equal positive spins or $m=0$ for adjacent spins makes the divisor an integer at least one. The zero-to-zero vector vanishes.

For $c=0,2$, interchange changes the highest polynomial by $(-1)^{i+j-J}$. A singleton survives only in that parity. Summing the signed column orbit of size $e$ from a representative row of orbit size $d$ gives the factor $d/\sqrt{de}=\sqrt{d/e}$. At $c=1$ the unequal grouped sides preclude this particular orbit formula. Reflection exchanging the two boundaries still exists. The code uses the full coupled basis. The spin weight $2J+1$ gives dimensions $18769,93845,469225$. The 21, 13 and 29 reduced blocks include the unique maximal spin in each case.

On the $2^{-108}$ grid, a root or input floor costs at most one unit, also for negative data. The ladder and $Z$ magnitudes are at most eight. Two rounded products therefore cost fewer than 40 units for $P$. A dot summand uses two normalized coefficients and two factors bounded by 16. Telescoping, even with 17 in place of 16 for approximate factors, costs less than $2^{13}$ units including multiplication floors. With at most 15 weights and coefficients $2,1,1$ before division by two, $2^{20}$ units cover `scalar`. In `last` at most five terms of weight at most two give error below $2^{10}$ units. Its magnitude is at most two by the terminal spin norm. The checked scalar magnitude is below 257. Multiplying by both reduced factors and the orbit factor costs under $2^{27}$ units per contribution. Two members with two side terms and one central term each cost less than $2^{-77}$ in absolute units.

Rounding to $1/D$, $D=2^{45}$, and copying the lower triangle consequently cost at most $1/D$ per entry against the symmetric target. The bound covers computed zeros. Accounting for all 5000 possible columns and the rounded shift gives operator error at most $5001/D$.

## Integer verification and spectral completeness

In [warm_compression.py, lines 32–184](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/pressure2/warm_compression.py), let $G=h/D$, $Y=y/T$, $Z=z/B$, $\Lambda=\mathrm{diag}(e)/D$ with $T=2^{51}$, $B=2^{21}$ and $D=8B^2$. The eigensolver and Cholesky routines only propose witnesses.

* **Integer products.** Before testing the sparse row sums there are at most 256 entries per row of magnitude below $50D$. The shift adds less than $15D$. For dense products $5000(16B)^2<2^{63}$ protects the initial squared norms. Checking both needed orientations of $z$ and the witness rows then bounds every absolute dot sum by $128B^2$ by Cauchy–Schwarz. Gram row sums fit since $5000\cdot129B^2<2^{63}$. [warm_int.py, lines 19–45](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/warm_int.py) calls [dot64](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/intdot.py) with the second argument transposed. It checks the signed 32-bit range and copies contiguous rows. The [kernel, lines 16–69](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/intdot.cpp) sign-extends packed entries, multiplies the low signed 32 bits per 64-bit lane, carries the preceding 128-term tiles forward and zero-pads unused output columns. The dot bound protects all partial sums.
* **Signed residual.** Five Euclidean digits of base 512 give $D=512^5$. Taking a floor at each carry is exact because $\lfloor(\lfloor x\rfloor+a)/512\rfloor=\lfloor(x+a)/512\rfloor$ for integer $a$, including negative $x$. Bounds $64D$ on absolute row sums and $8D$ on energies imply carry magnitude at most $72D$ by induction. The predivision bound $512\cdot72D<2^{63}$ also covers the leading word of magnitude at most 128. Thus $w=\lfloor T(GY-Y\Lambda)\rfloor$ entrywise. The upper magnitude $\max(-w,w+1)<2^{18}$ allows $5000\cdot32$ squares per signed sum before conversion to Python integers.
* **Complement.** The Gram defect below $1/10$ and $\Vert Y-Z\Vert\le5000/(2B)$ imply $\sigma_{\min}(Y)>.9$ when columns are present. The signed discrepancy of $G$ rounded to grid $1/B^2$, plus $16ZZ^{\ast}-(21/4)I$, minus the witness Gram matrix has absolute row sums below $1/8$. The numerator bound $(64+1+6+16\cdot128+128)B^2<2^{63}$ precedes the tighter per-entry check below $B^2$ for row summation. On $\mathrm{ran}(Y)^\perp$, the penalty costs at most $16\Vert Z-Y\Vert^2$. This compression of $G$ is bounded below by

$$
21/4-1/8-5000/(2B^2)-16(5000/(2B))^2>5.
$$

For the polar decomposition $Y=UP$, put $R=GY-Y\Lambda$ and $X=U^{\ast}GU-\Lambda$. Then $XP+PX=U^{\ast}R+R^{\ast}U$. Diagonalizing $P$ bounds $\Vert X\Vert_F$ by $\Vert R\Vert_F/.9$. Projecting $R$ off $U$ gives the same bound for the off-diagonal block. Its Hermitian completion has the norm of that one block. Thus the exact shifted matrix lies within

$$
5001/D+2\cdot10^{-10}/.9<\epsilon=5\cdot10^{-10}
$$

of the direct sum of $\Lambda$ and the complement compression. An empty trial uses only the complement, and a full trial only the polar estimate. Sorted eigenvalues match by min–max even if a listed center exceeds five. Each omitted center costs at most $e^{-40}$ before multiplying the upper sum by $(1-8\epsilon)^{-1}$. The lower sum drops omitted terms and takes factor $1-8\epsilon$. The exponential routine rounds degree-20 terms outwards at $|x|/512\le1/8$, bounds the remainder by twice term 21, squares nine times and reverses endpoints upon inversion.

## Recorded margins and final sign

The [signed transcript, lines 3–77](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/review/logs/warmint.log) has 63 blocks, 801 proposed columns and 66598 omitted dimensions. Its largest Gram, squared residual and complement numerators are $65731196$, $7123256$ and $11917547018$, respectively, in units $B^{-2},T^{-2},B^{-2}$. The [earlier transcript](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/compression.log) agrees at all six outward endpoints. Both use the same coupled assembly. The saved logs contain summary inequalities, so verifying the individual matrix products afresh requires a rerun.

| Required side | Outward transcript endpoint | Slack to required threshold in units of $10^{-15}$ |
|---|---:|---:|
| $M_0\le2.06297690$ | 2.062976891162719 | 8837281 |
| $M_1\ge2.09653454$ | 2.096534550492936 | 10492936 |
| $M_2\le2.13083802$ | 2.130838010088451 | 9911549 |

For $H=1.0182$ and $y=.966$, the coarse bounds give

$$
M_2-1.9842M_1+.9835812M_0\le-.00000051939372<-4\cdot10^{-7}.
$$

Hence the compact self-adjoint scalar operator has an eigenvalue in $(y,H)$, since otherwise $(L-HI)(L-yI)$ would be positive there. The angular weights in the [thermal trace argument](thermal-trace.md) give each spin $s$ integer multiplicity $d_s=1-s+\sum_{a=2,3,5}\lfloor s/a\rfloor$. Directly $d_s\ge(s-29)/30>-1$, so every multiplicity is nonnegative and $d_0=1$. With $A=1.911$ and the separate physical bound, reserve the eighth power $z$ of one selected eigenvalue. The scalar sum at 224 is at most $z^{28}+(A-z)^{28}$, valid for either sign of all other eigenvalues. Convexity, symmetry and $H^8+y^8>A$ put the maximum at $H^8$.

Finally, the [twist estimate](thermal-trace.md) restores winding terms. Even powers give nonnegative Fourier coefficients and the scalar part $q_0-q_1$. The lost sum is $3q_1+2\sum_{w\ge2}q_w$. The single transverse bond has block norms $\sqrt{22},(3+\sqrt{33})/2,\sqrt{12},2,0$ by absolute magnetization $0,\ldots,4$. Distributing the imaginary twist with $t=2/75$ and comparing the Hermitian part therefore permits $4.7$ per bond. [one_sign.py, lines 22–42](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/pressure2/one_sign.py) uses the quadratic lower Taylor bound for the positive exponential to justify $.9868$, and the degree-23 reciprocal bound for $e^{-224t}<.003$. The [recorded ceiling](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/onesign.log) is

$$
F_{224}(8)\le
\frac{H^{224}+(A-H^8)^{28}}
{1-.9868^{224}(3+2\cdot.003/(1-.003))}
\le67.119056810<67.3.
$$

This implication requires no hypothesis about the largest scalar eigenvalue or the long-ring ground energies.
