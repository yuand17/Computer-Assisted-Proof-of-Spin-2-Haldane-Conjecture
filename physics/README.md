# A 296-site certificate for a positive periodic spin-two Haldane gap

**Claim for [Left to Solve](https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap).** The full first gap on every even ring of length at least four is at least $J/120000$. In particular the requested even-length liminf is positive. The argument also gives a rational upper bound by an explicit spin excitation.

For the isotropic bilinear spin-two ring at zero field, put $h_N=H_N/J=\sum_{i=0}^{N-1}\mathbf S_i\cdot\mathbf S_{i+1}$ with $J>0$, indices taken modulo $N$ and $\mathbf S_i^2=6$. Write $E_N$ for its ground energy and $\delta_N$ for the difference from the ground to the next distinct energy, both in exchange units. We obtain

$$
\boxed{\displaystyle
 \frac{1}{120000}\le \inf_{N\ge4,\ N\ {\rm even}}\delta_N
 \le\liminf_{N\to\infty,\ N\ {\rm even}}\delta_N
 \le 0.587493286 .}
$$

The verified interval concerns the full Hilbert space. It does not require convergence of the gaps. All finite spectra, bounds and inequalities used below are computed from the Hamiltonian and explicit trial coefficients or derived analytically. Run `python -I run.py` with assertions enabled. The verifier uses Python 3.12, NumPy 2.2.6 and ordinary binary64 CPU arithmetic as specified below. Its last line gives rational endpoints. It requires no stored eigenvalue enclosures, network connection, optimizer, external data or compiled extension beyond NumPy.

### What changed in this calculation

This certificate adapts the argument of Dong Yuan, Weikang Li, Si Jiang and Qi Ye, [*The periodic spin-two Haldane gap*, 12 December 2026](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/paper/spin2-en.tex). It uses the fixed-ring spectral ordering and spacetime trace identities of their Sections 2 and 3. We give the arguments below for completeness. The two-direction method originates in [the periodic spin-one proof](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026) and is developed further in [Sirui Lu's spacetime bootstrap](https://github.com/LionSR/CertifiedGaps). The upper endpoint uses the spin excitation and reflection argument of [the earlier zero-lower-endpoint submission](https://github.com/lefttosolve2/open-math-agents/pull/272952).

The numerical proof uses a six-site thermal calculation, a positive vector on ten sites, and local insertions on at most three sites of periodic matrix product trials. We need energy moments only through 296 sites. The proof never forms a 296-site Hamiltonian. A scalar inequality on the existing trial spectrum suffices at $16\cdot296=4736$. A diagonal bound for a positive map and a small Schur complement replace factorizations of large transfer blocks. Minimizing the energy variance of the trial tensors makes second moments sufficient throughout. The larger fourth-moment computation and the existing manuscript's numerical conclusions play no role in the checks.

Set $K=4.761248216$ exactly and define

$$
G_N=h_N+NK I,\qquad x_N=E_N+NK,\qquad a_N=-x_N,\qquad F_N(t)=\mathrm{Tr}\exp(-tG_N).
$$

All terminating decimal thresholds in the mathematics are rational. Numerical cutoffs used in the transfer computation are the exact binary64 values passed to the tests. The logic of the computation is as follows.

1. The full first excitation occurs in a triplet and $\delta_N\ge 2/N$. Both the temporal and spatial power sums have at least three copies at their second weight. The energy density is nondecreasing in even length.
2. `energies` proves $a_{296}\le 1/4440$ and, by a variational limit, $a_N\ge0$ at every even length. The first sign uses two applications of the exclusion polynomial at each step. The second uses the variational principle directly.
3. `heat` gives $F_{296}(23/4)<4800$. After damping, the two directions of the trace allow `tail` to prove a positive lower bound for all even lengths.
4. An explicit variational excitation bounds the upper end. Apart from that argument, all steps through the lower bound are finite-dimensional or use the stated compact history operator and controlled limits.

### Guide to the numerical certificate

The program checks the following statements in one run. For an audit, the functions in the middle column are the places to look. Every comparison is recalculated. The compressed data contain trial coefficients only.

| Step | Code | Quantity certified |
| --- | --- | --- |
| Ten-site start | `ten` | $E_{10}\ge-47.95$ from a positive vector |
| Angular reduction | `angular_check`, `Channel` | Signed magnetic matrix elements, multiplicities and a rational check of each action bound |
| Spectral coverage | `count`, `positive`, `block` | An upper count and disjoint residual intervals for both signs in every reduced block |
| Energy comparisons | `insert`, `measure`, `energies` | 40 strictly negative upper endpoints, each below $-10^{-8}$, and the sign of the limiting trial slope |
| Warm trace | `heat`, `inputs` | Five twists on six sites, three auxiliary traces and $F_{296}(23/4)<4800$ |
| All even lengths | `purity`, `tail` | Four exhaustive cases, followed in the proof by an infinite doubling argument |
| Upper endpoint | end of `enclosure` | Exact three-site inequalities and final rational comparison |

The numerical input to the propagation argument consists of three inequalities

$$
 a_{296}\le\frac1{4440},\qquad a_{4736}\ge0,\qquad F_{296}(23/4)<4800 .
$$

Run `python -I run.py --inputs-only` to stop at these three bounds. This mode writes the corresponding weak inequalities with $x_N=-a_N$ as JSON. For the second bound the checker uses a finite power comparison. The argument for the all-length sign also supplies the upper endpoint. The trial transfer of Sections 2–4 and the history operator of Sections 1 and 5 play different roles. Only the latter describes the physical partition functions. At no step is a virtual transfer gap interpreted as a physical gap.

The program prints intermediate checks to standard error. A run on a different CPU may produce different candidate eigenvectors and small changes in the certified margins. The assertions check the inequalities needed on that very run. Failure of any test stops the computation before the JSON line.

## 1. Physical and spatial spectra

### A stable polynomial and its minor

Use four spin-half strands per site and the isometry sending digit $a=m+2$ to the normalized sum of binary words of weight $a$. The symmetric subspace carries spin two by the ladder matrix elements. Rotate one sublattice by $\pi$ about $z$, changing the sign of each transverse exchange. For a strand matrix $D$ preserving occupation, use the symbol

$$
P_D(x,y)=\sum_{S,T}D_{S,T}x^S y^{T^c}.
$$

Stability means nonvanishing when each variable has positive imaginary part. Products, extraction of coefficients and coefficientwise limits of fixed bounded degree preserve stability, allowing a zero polynomial. For limits one can restrict to a complex line through a putative interior zero on which the limit is nonzero as a polynomial, and use the one-variable Hurwitz theorem. Specialize real arguments by approach from above. The leading coefficient in a variable is obtained by scaling its value at $iR$ and taking $R\to\infty$, so the degree cannot drop for interior choices of the remaining variables. Differentiation then follows from the logarithmic derivative, a sum of inverses of differences from roots in the closed lower half-plane. Its imaginary part is strictly negative in the open upper half-plane. Differentiation followed by specialization extracts coefficients. Matrix composition extracts the product of all middle variables, since an occupied set and the complement of the next one must partition the middle set.

On two neighboring strands the signed exchange is $I/4-|\psi\rangle\langle\psi|/2$ with $\psi=|10\rangle+|01\rangle$. Its heat gate, up to a positive factor, is $I+c|\psi\rangle\langle\psi|$, $c=(e^\tau-1)/2$. This gate and the within-site permutation average have symbols

$$
(x+u)(y+v)+c(x+y)(u+v),\qquad
\big[(x+u)(y+v)+(x+v)(y+u)\big]/2 .
$$

Their Hessians have eigenvalues $(2+2c,-2c,-2,0)$ and $(2,0,-1,-1)$ respectively. A nonzero homogeneous quadratic with real nonnegative coefficients is stable exactly when its Hessian has just one positive direction. Indeed a zero with imaginary part $s>0$ requires a real part orthogonal to $s$ in this form with the same positive squared length. Repeated cycles of the three adjacent permutation averages converge to each site's symmetric projection, since on its orthogonal complement equality in the norm contraction would require a common fixed vector. The sum of sixteen strand exchanges restricts to the physical bond and commutes with site permutations. The finite product formula with the site projections at both ends therefore gives stable symbols and nonnegative entries for the embedded signed heat kernel and individual bond gates.

The following comparison will be used twice. Let $T$ be real symmetric positive definite and block diagonal in occupation. Use a real embedding $W$. Suppose $D_r=WT^rW^{\ast}$ has nonnegative entries and stable symbol for every positive integer $r$, with $W$ injective and occupation preserving. In an interior block $k$, suppose the image of a top eigenvector is strictly positive on the $k$-sets. Write $\lambda_k,\lambda_{k,2}$ for the two largest eigenvalues counting multiplicity when the block has dimension at least two. Then

$$
\lambda_{k,2}\le\sqrt{\lambda_{k-1}\lambda_{k+1}}.
$$

For neighboring $k$-sets $S=I\cup\lbrace i\rbrace ,S'=I\cup\lbrace j\rbrace$ write $U=S\cup S'$, $d_X=D_r(X,X)$ and $c=D_r(S,S')$. Extract $x^I y^{U^c}$, setting unused variables other than $x_i,x_j,y_i,y_j$ to zero. The quadratic is

$$
d_U x_i x_j+d_I y_i y_j+d_S x_i y_j+d_{S'}x_j y_i+c(x_i y_i+x_j y_j).
$$

If the extracted quadratic vanishes then all of its coefficients vanish and the following bound is immediate. Otherwise, with $a=d_Id_U$, $b=d_Sd_{S'}$, $e=c^2$, its Hessian determinant is $(a-b-e)^2-4be\le0$. Thus $0\le b-e\le2\sqrt{ab}$ using Gram positivity. For orthonormal eigenvectors $\chi_1,\chi_2$ of the first two eigenvalues, take $u_i=W\chi_i$ with $u_1>0$. Injectivity implies that $u_2/u_1$ cannot be constant. Some neighboring pair sees different ratios since single exchanges connect all $k$-sets. Its minor is at least $\eta(\lambda_k\lambda_{k,2})^r$ for some fixed $\eta>0$ by Cauchy–Binet. Indeed one summand in the Gram minor is
$\eta(\lambda_k\lambda_{k,2})^r$ with $\eta=|u_1(S)u_2(S')-u_2(S)u_1(S')|^2>0$, and the other summands are nonnegative. The upper estimate follows from $\sqrt b-\sqrt e\le\sqrt a$. Since $d_X\le\Vert W\Vert ^2\lambda_{|X|}^r$, the comparison is

$$
 \eta(\lambda_k\lambda_{k,2})^r
 \le 2\Vert W\Vert ^4 \lambda_k^r(\lambda_{k-1}\lambda_{k+1})^{r/2}.
$$

Cancel $\lambda_k^r$ and take $r$-th roots at fixed size.

### The physical gap

In each fixed magnetization sector the signed heat kernel has positive entries. A scalar shift of the negative Hamiltonian has nonnegative entries and hops along the open path already connect all allocations, by moving occupation successively to the leftmost vacancy. Perron–Frobenius gives the required positive vector with $W$ the site embedding. Let $\epsilon_m$ denote the lowest eigenvalue of $h_N$ in magnetization $m$ and $\epsilon_{0,2}$ the second eigenvalue in the neutral block, counted with multiplicity. The minor bound in block $k=2N$ with $T=e^{-h_N}$ in signed coordinates and spin reversal gives

$$
 \epsilon_{0,2}\ge(\epsilon_{-1}+\epsilon_1)/2=\epsilon_1 .
$$

A product of four strand singlets between each matched pair of opposite sublattices, projected to the symmetric sites, has nonzero nonnegative signed components up to a common sign. It overlaps the simple neutral minimum, which therefore has spin zero. Replacing one strand singlet with $|11\rangle$ gives a spin-one highest vector with the same overlap property in charge one. Every integer-spin multiplet has a neutral state, and every positive-spin one meets charge one. The triplet at $\epsilon_1$ contributes a neutral member, forcing $\epsilon_{0,2}\le\epsilon_1$. Thus the ground is a unique singlet, and the next energy $\epsilon_1=\epsilon_{0,2}$ occurs at least three times. Possible ties with singlets cause no problem.

For the field estimate minimize the lowest energy over real $b_i$ of

$$
h_N+\sum_i[-b_i(S_i^z+S_{i+1}^z)+b_i^2 I/2].
$$

A minimum exists by coercivity. Choose one with the fewest nonzero fields. Cut through any nonzero field and the opposite bond, and choose the reflected time-reversed basis on the right. If $C$ is the coefficient matrix of a normalized ground vector, then $\Vert C\Vert_F=1$. A right spin is represented by $-\overline L$ in the chosen basis, so its action on coefficients is right multiplication by $-L$. Since each endpoint has Casimir 6, each cut energy plus 6 is half the sum of $\Vert LC-CL-bC\Vert_F^2$ over the three left endpoint spin components $L$, with $b$ zero except for $z$. Write $P=\sqrt{CC^{\ast}}$, $Q=\sqrt{C^{\ast}C}$. This square dominates the mean of $\Vert LP-PL\Vert_F^2$ and $\Vert LQ-QL\Vert_F^2$. For $C=U\mathrm{diag}(s_i)V^{\ast}$, $A=U^{\ast}LU$, $B=V^{\ast}LV$, the difference is

$$
\sum_i s_i^2|A_{ii}-B_{ii}-b|^2+
 2\sum_{i\lt j}s_i s_j|A_{ij}-B_{ij}|^2\ge0.
$$

Reflecting each half separately, negating copied interior fields and zeroing both cut fields, the trials $P,Q$ preserve the mean sum of the interior energies by their marginals. Both reflected configurations must minimize the energy. If the interiors had $l,r$ nonzero fields, the new counts are $2l,2r$. Their mean $l+r$ is strictly less than the old count, a contradiction. Hence zero fields minimize. For constant $b_i=b$, the comparison on magnetization $m$ reads $\epsilon_0\le\epsilon_m-2bm+Nb^2/2$. Set $b=2m/N$ to get $\epsilon_m-\epsilon_0\ge 2m^2/N$. Together with the ordering this gives $\delta_N\ge2/N$.

### Spatial spectrum and multiplicities

At fixed $t>0$ put $L_\alpha=iS^\alpha$. In a basis fixed by spin-two time reversal these are real. On each bond take histories of ordered times in $(0,t)$ and Cartesian labels, with simplex Lebesgue measure, counting measure on labels, and a unit atom at the empty history. The spatial kernel at histories $u,v$ is $e^{-tK}$ times the trace of the merged chronological word of $L_\alpha$. It is real symmetric and Hilbert–Schmidt, by the bound $5\cdot2^{|u|+|v|}$ before the shift and the factorial simplex volumes. In fact $\Vert L\Vert_{\rm HS}^2\le25e^{-2tK}(\sum_{k\ge0}(12t)^k/k!)^2<\infty$. The history rotation $U_\theta$ rotates all colors about $z$. Expanding the heat exponential and interleaving histories gives the partition function twisted on one seam,

$$
 F_N(t,\theta)=\mathrm{Tr}(L^N U_\theta),\qquad
 F_N(t)=\sum_j\rho_j(t)^N ,
$$

with $L$ this kernel and $\rho_j$ its eigenvalue moduli. A matched pair of events gives the negative exchange. Rotating one end of a seam gives phases $e^{\pm i\theta}$ on its hops. Absolute summability follows from $5^N e^{12Nt}$ before shifting. The kernel commutes with the rotations, and its nonzero eigenspaces are finite-dimensional sums of integer-spin representations. Denote the ordered moduli in axial weight $w$ by $r_{w,j}$, appending zeros. The Fourier coefficient at $w$ is their $N$-th power sum. This follows first for histories of bounded length by Fubini. One can then remove the cutoff using Hilbert–Schmidt convergence for the kernel and the absolute bound on the ordered series.

For the second modulus use the checkerboard product at depth $p$ with $2p$ alternating layers. For the signed two-site gate $G$ at time $t/p$ without shift, turn the indices as

$$
 R_{(a',4-a),(4-b',b)}=G_{a'b',ab}.
$$

It is strictly positive entrywise within each allowed charge block. Conjugating $G$ on the second site by the spin flip gives the exponential of $(t/p)\sum A_\alpha\otimes A_\alpha$, with $A_\alpha=S^z,S^+/\sqrt2,S^-/\sqrt2$. Regrouping as $(a',a)$ against the two other indices gives a Gram matrix of vectorized words in the real $A_\alpha$ with positive coefficients. They span all matrix units by diagonal interpolation and ladder powers. Conjugation on the second turned digit by the flip gives $R$, so $R$ is positive definite. In the strand symbol the turned outputs are $A',A^c$ and the inputs $(B')^c,B$ for the original subsets $A',B',A,B$. Complementing inputs recovers the original variables up to permutation. The binomial normalizations are invariant under complementation. Thus the turned symbol remains stable.

Write $A,B$ for the two products of these turned gates on temporal pairs $(j,j-1)$ of even and odd $j$ modulo $2p$. At spatial position $i$ and time layer $j$ use the digit after the layer for even $i+j$ and its complement otherwise, activating bond $(i,i+1)$ for even $i+j$. This is exactly the regrouping above. On the seam each $a'-a$ is the sum of the two corresponding digits minus four, counting each time index once. If $M$ is the sum of all $2p$ turned digits minus $4p$, the checkerboard trace at length $2m$ is

$$
\mathrm{Tr}(T_p^m e^{i\theta M}),\qquad T_p=e^{-2tK} A^{1/2}BA^{1/2}.
$$

Within a sector $AB$ admits diagonal stays and unit transfers along every adjacent pair, hence is primitive. With $V$ the site embedding use $W=VA^{1/2}$. The top eigenvector has positive image by similarity to $AB$. The symbol for $WT_p^rW^{\ast}$ is stable since up to a scalar the matrix is $V(AB)^r A V^{\ast}$. Thus the minor bound applies without requiring a stability assertion for $A^{1/2}$. With $\lambda_{p,w,j}$ the eigenvalues of $T_p$ in sector $M=w$ in decreasing order, it gives

$$
 \lambda_{p,0,2}\le\sqrt{\lambda_{p,-1,1}\lambda_{p,1,1}}.
$$

For each fixed $m\ge2$ the finite product formula converges uniformly in real twist by unitary conjugation of the seam gate and the one-step error of order $p^{-2}$. Thus in sector $w$ the $m$-th power sums of the eigenvalues $\lambda_{p,w,j}$ converge to those of $r_{w,j}^2$. The measures $\sum_j\lambda_{p,w,j}^2\ \delta_{\lambda_{p,w,j}}$ have uniformly bounded mass and common compact support by the second power sums. Polynomial approximation gives weak convergence. Integrating $x^{-2}\mathbf1_{x>c}$ for $c>0$ outside the limiting list counts entries and preserves multiplicities in the limit. Taking thresholds on either side of each value, then down to zero, gives convergence of ranked entries. Consequently $r_{0,2}\le r_{1,1}=r_{-1,1}$.

The imaginary-twist estimate proved below at $23/4$ works at any fixed $t>0$ by taking $u>0$ small enough that $t\sqrt{22}(\cosh u-1)<u$. Taking even $N$-th roots in the weight-one comparison gives $r_{1,1}<r_{0,1}$. Weight one occurs since a single occupation can hop once around the ring, contributing positively in the exponential series of the signed nonnegative Laurent matrix $4NI-h_N$. Hence the leading modulus is simple. The second occurs in a positive-spin multiplet, including weights $0,\pm1$. For every even $m\ge n$ the spatial sum implies $F_m(t)\le F_n(t)^{m/n}$ by comparing sequence norms. Taking $-t^{-1}\log$ and then $t\to\infty$ gives $E_m/m\ge E_n/n$.

## 2. Ground energies from periodic trial states

### Why two comparisons suffice

For a nonzero trial $\psi$, let $Z,Y,U$ be its three **unnormalized** moments $\langle\psi,G_N^j\psi\rangle$, $j=0,1,2$. The physical gap just proved gives

$$
 P(x_N)\ge0,\qquad P(y)=U-(2y+2/N)Y+y(y+2/N)Z.
$$

Indeed each spectral contribution at $y=x_N$ has the factor $d(d-2/N)$ at excitation energy $d$. If the preceding ring established a shifted energy density at least $-a$, then $x_N\ge-Na$. The checker chooses $b<a$ and tests $P(-Na)<0$, $P(-Nb)<0$. Convexity excludes the whole interval and gives $x_N>-Nb$. A small variance without the first sign would not exclude the other branch. This argument uses the full spectrum and needs no information about the trial's overlap with the ground.

### The ten-site seed

Every integer-spin multiplet meets magnetization zero. After the sublattice sign change conjugate $80I-2h_{10}$ by the diagonal $\prod_i\binom4{a_i}^{-1/2}$ on the left and its inverse on the right, in the sector $\sum a_i=20$. The diagonal becomes $80-2\sum_i(a_i-2)(a_{i+1}-2)$. From adjacent digits $(x,y)$ the two hops have row weights $(4-x)y$ and $x(4-y)$ by cancellation of the ladder square roots. The matrix $C$ is nonnegative.

The program enumerates all 856,945 words and uses the 22,159 orbits of rotations, reversal and simultaneous digit complementation. Row ratios for a positive orbit vector lifted to the full sector are constant on these orbits because the displayed matrix commutes with the permutations. No symmetry of an unknown eigenvector is required. With $B=2^{44}$, write the test vector as $v=Bh+l$, $0\le h,l<B$. The row sums are at most 480. Using $H=Ch,L=Cl$, integer division updates to $\lfloor(BH+L)/176\rfloor$. Every limb product, remainder and comparison is below $2^{60}$ in absolute value. The test in `ten` checks positivity and $1759v\ge10Cv$ using the integer quotient and remainder by $B$. Conjugation by the positive vector bounds the largest eigenvalue by $175.9$, proving $E_{10}\ge-47.95$.

### The 20 comparisons

At each $N$ the outgoing bound is $x_N/N>-b$ in the notation above. The table gives $10^6 b$ in the same order as the ring lengths. The first incoming $a$ is $4.795-K$ from the ten-site test, and each subsequent $a$ is the previous $b$. This sequence is an explicit choice of thresholds, not a table of previously measured moments.

| Trial dimension | Ring lengths | Outgoing density thresholds in millionths |
| ---: | --- | --- |
| 111 | 12, 14, 16, 18, 20, 24, 28, 32, 36 | 23200, 16700, 12570, 9740, 7750, 5300, 3880, 2900, 2280 |
| 280 | 42, 48, 56, 64, 74, 80 | 1500, 1060, 710, 510, 363, 310 |
| 500 | 96, 120, 160 | 136, 66, 31 |
| 1357 | 240, 296 | $14/5$, $10^6/(15\cdot296^2)$ |

For example, at the last length the tested interval in **total** shifted energy is $[-296(14/5)10^{-6},-1/4440]$. At each endpoint $-m$ the code takes the upper endpoint of $U+(2m-2/N)Y+m(m-2/N)Z$. Thus $x_{296}>-1/4440$. The limiting sign uses only the leading mode of the last trial and is proved in Section 3.

### Trial definitions

The four entries of `PACK` encode only real trial coefficients. The first tensor is obtained by rotating and requantizing [the original 111-dimensional trial](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/p111_36.json). The other tensors were chosen by minimizing the stationary variance per site with different virtual spin multiplicities. Optimizer accuracy, the quality of the rotation and the effect of quantization are immaterial. The decoded integers themselves define the trial.

| Virtual dimension | Multiplicities in order from spin zero | Physical lengths | $q$ | $p$ |
| ---: | --- | --- | ---: | ---: |
| 111 | 3, 7, 6, 4, 2, 1 | 12, 14, 16, 18, 20, 24, 28, 32, 36 | .014 | 0 |
| 280 | 7, 16, 17, 12, 5, 1 | 42, 48, 56, 64, 74, 80 | .39 | .20 |
| 500 | 13, 30, 29, 20, 10, 2 | 96, 120, 160 | .646 | .36 |
| 1357 | 22, 56, 64, 53, 31, 13, 3, 1 | 240, 296 | .84 | .52 |

The cutoffs $p<q$ govern only the transfer certificate. In particular $q$ has no interpretation as a physical gap. Decode Base85 and zlib, take three byte planes in increasing significance and recover signed integers by the inverse of $v\mapsto 2|v|-\mathbf1_{v<0}$. Read blocks in increasing lexicographic order of $(i,j)$ with $i\le j$, $|i-j|\le2\le i+j$, taking only the upper triangle for $i=j$. The matrices $b_{ij}$ below are these entries divided by $2^{19}$, with $b_{ji}=(-1)^{i+j} b_{ij}^{\mathsf T}$. Write the virtual space as $\bigoplus_i\mathbb C^{d_i}\otimes V_i$, where $V_i$ is spin $i$.

On monomials $x^a y^{4-a}u^c v^{2j-c}$ apply $(\partial_x\partial_v-\partial_y\partial_u)^{2+j-i}$ and set $(u,v)=(x,y)$. Let $P_{ij}(a,c)$ be the resulting coefficient. This contraction uses the invariant alternating tensor. With monomials normalized by the square roots of binomial coefficients it gives the usual equivariant map $V_2\otimes V_j\to V_i$. Put

$$
 c_{ij}=\sum_{a+c=2+j-i}\binom4a\binom{2j}c P_{ij}(a,c)^2 .
$$

The letters $A_a$ ($0\le a\le4$) have multiplicity block from magnetic $q'$ of $V_j$ to $r=q'+a-2$ of $V_i$ equal to

$$
 b_{ij}\  P_{ij}(a,j+q')
 \sqrt{\frac{\binom4a\binom{2j}{j+q'}}{(2i+1)c_{ij}\binom{2i}{i+r}}}.
$$

Other entries vanish. The squared normalization $c_{ij}$ comes from the lowest output row and applies to each row by rotation invariance. The adjoint identity $A_a^{\ast}=(-1)^a A_{4-a}$ follows from the transposed blocks and is also tested using signed squares. For a word $v$, write $A_v$ for the product in order. Set $\psi(v)=\mathrm{Tr}A_v$ with no physical normalization factor. For a local operator $O$ put

$$
 \Phi_O(X)=\sum_{u,v} O_{vu} A_u X A_v^{\ast},\qquad T=\Phi_I
$$

where $T$ uses one site. This $T$ acts on trial matrices and is separate from the physical or history transfers of Section 1. It is completely positive and self-adjoint. For $h=\mathbf S_1\cdot\mathbf S_2$ and $Y_{ij}=\mathbf S_i\cdot\mathbf S_j+K I$, define insertions

$$
 B=\Phi_{Y_{12}},\qquad V=\Phi_{Y_{12}^2},\qquad
 W=\Phi_{Y_{12}Y_{23}+Y_{23}Y_{12}} .
$$

Vectorizing and closing both virtual lines gives the following exact trace formulas, with $k=N-4$,

$$
\begin{aligned}
 Z&=\mathrm{Tr}T^N,\qquad Y=N\mathrm{Tr}(BT^{N-2}),\\
 U/N&=\mathrm{Tr}(VT^{N-2}+WT^{N-3})
       +\sum_{j=0}^k\mathrm{Tr}(BT^jBT^{k-j}).
\end{aligned}
$$

Fix the first bond by translation. The second is identical, a neighbor in either order, or one of $N-3$ disjoint bonds. The insertions are self-adjoint by the letter identity, reversal and simultaneous spin flip. They are rotation scalars of even exchange parity.

### Angular coordinates

Let $J_\alpha$ be the virtual spin matrices, $\mathcal L_\alpha X=J_\alpha X$, $\mathcal R_\alpha X=-XJ_\alpha$, $D_\alpha=(\mathcal L_\alpha-\mathcal R_\alpha)/2$. Conjugation is generated by $\mathcal L+\mathcal R$. On maps $V_j\to V_i$ a highest component of spin $s$ has entries

$$
 \frac{\binom{i+j-s}{j+q'}}{\sqrt{\binom{2i}{i+q'+s}\binom{2j}{j+q'}}}
 \qquad\text{at }(q'+s,q'),\quad -j\le q'\le i-s.
$$

Applying the raising operator gives zero by the adjacent binomial identity. Its squared norm is `hs(i,j,s)`. Use one normalized component for each $|i-j|\le s\le i+j$ and restore the multiplicity $2s+1$ in all traces. At the output entry $(s-j,-j)$ the raw binomial numerator is one. Substituting the two letters cancels the two input binomial denominators. Thus the block of $T$ acts as

$$
 (TX)_{ij}=\sum_{k,l}\alpha_{ij,kl} b_{ik}X_{kl} b_{jl}^{\mathsf T}.
$$

The angular coefficient is the sum of $\binom4a\binom{k+l-s}{l+q'}P_{ik}(a,k+q'+s)P_{jl}(a,l+q')$ over $q'=2-j-a$ and legal terms, multiplied by

$$
 \sqrt{\frac{\mathrm{hs}(i,j,s)}{\mathrm{hs}(k,l,s)(2i+1)(2j+1)c_{ik}c_{jl}}}.
$$

`coeff` returns its signed square. Transposition followed by a virtual half-turn about $y$ interchanges the two multiplicity labels and contributes $(-1)^{i+j-s}$ on the highest component. This follows by applying $|i,r\rangle\mapsto(-1)^{i-r}|i,-r\rangle$ to the transposed formula. It commutes with $T$ since the letters are real and covariant. Split into the two eigenvalues $e=\pm1$ of this involution. An orbit has size one or two. On states normalized by the square root of that size, one may sum over the input orbit using a single output representative, multiplying by the square root of the output-to-input orbit-size ratio. This gives `panel` and the equivalent `mat` multiplication. The code checks the full count $\sum_{s,e}(2s+1)d_{s,e}=D_{\rm bond}^2$.

### Computing each insertion without dense physical operators

Write $F_\alpha=[D_\alpha,T]$, $C=\sum D_\alpha^2$ and $H=\Phi_h$. Commuting $\mathcal L_\alpha$ through a word telescopes on neighboring virtual legs and inserts the transpose of the total physical spin on the ket. On rotation scalars the commutator with $D_\alpha$ is the same. It follows that

$$
 H=\sum_\alpha F_\alpha^2,\qquad
 \Phi_{h^2}=\tfrac12\sum_\alpha [D_\alpha,[D_\alpha,H]]-6H .
$$

For the latter use $\mathbf S_{\rm tot}^2=12+2h$ on two spins. Writing $J_\alpha'=\mathcal L_\alpha+\mathcal R_\alpha$, we have $D_\alpha=\mathcal L_\alpha-J_\alpha'/2$. For a scalar $X$, the identities $[J_\alpha',X]=[J_\alpha',\mathcal L_\alpha]=0$ also give $[J_\alpha',[\mathcal L_\alpha,X]]=0$, so the replacement by $\mathcal L_\alpha$ is valid twice. Also $[D_\alpha,F_\gamma]$ is the average of the two orders of the corresponding $\mathcal L$ commutators, by the Jacobi identity and invariance of $T$. Hence the unshifted overlap insertion is $2\sum_{\alpha,\gamma} F_\alpha [D_\alpha,F_\gamma] F_\gamma$. For an arbitrary real column $x$ put $y_\alpha=D_\alpha x$, $z_\alpha=D_\alpha Tx-Ty_\alpha$, $d=\sum_\alpha D_\alpha z_\alpha$. Moving $F_\alpha^{\ast}=-F_\alpha$ to the other side gives the formulas in `insert`,

$$
\begin{aligned}
 Hx&=\sum_\alpha D_\alpha Tz_\alpha-Td,\qquad Bx=Hx+KT^2x,\\
 \langle V\rangle_x
 &=\langle (C-6)x,Hx\rangle+\sum_{\alpha,\gamma}\Vert F_\gamma y_\alpha\Vert ^2
     +2K\langle x,Hx\rangle+K^2\Vert Tx\Vert ^2,\\
 \langle W\rangle_x
 &=-2\langle d,Hx\rangle
    -2\mathrm{Re}\sum_{\alpha,\gamma}\langle D_\gamma z_\alpha,F_\alpha z_\gamma\rangle
    +4K\langle Tx,Hx\rangle+2K^2\langle Tx,T^2x\rangle .
\end{aligned}
$$

Here $C$ has diagonal $[i(i+1)+j(j+1)]/2-s(s+1)/4$. No proposed eigenvalue is substituted for $Tx$.

For clarity, the vector operator $D$ preserves the two copy labels, reverses exchange parity and connects spins $s,t$ with $|s-t|\le1\le s+t$. Its reduced coefficient before magnetic factors is

$$
 j_{st}=
 \begin{cases}
 [i(i+1)-j(j+1)]/[2s(s+1)] & s=t>0,\\
 -\sqrt{\dfrac{((i+j+1)^2-h^2)(h^2-(i-j)^2)}{4h^2(4h^2-1)}}& |s-t|=1,\quad h=\max(s,t).
 \end{cases}
$$

The magnetic factor for $D_z$ from $(t,m)$ to $(s,m)$ is $z(s,t,m)=m$ at $s=t$, otherwise $\sqrt{h^2-m^2}$. For $D_+$ from $(t,m)$ to $(s,m+1)$ use $p(s,t,m)$ obtained from $D_+=[D_z,\mathcal L_++\mathcal R_+]$. The functions `z2` and `p2` store their signed squares and set out-of-range terms to zero. The code checks these entries with rationals. In fact, holding the two binomial denominators implicit, lowering a component of weight $m$ replaces its raw entries $w(q')$ by

$$
 (i+q'+m)w(q')-(j-q'+1)w(q'-1).
$$

Its initial squared norm is multiplied at weight $m$ by $(2s)!(s-m)!/(s+m)!$. On raw entries in weight $m$, $2D_z$ multiplies by $m+2q'$. From weight $m-1$ to $m$, $2D_+$ gives $(i-m-q'+1)w(q')+(j+q'+1)w(q'+1)$. This explains `angular_check` including its verification of orthogonality, signs and zero entries.

A contracted index from spin $s$ through $t$ contributes $f(s,t)=z(s,t,m)^2+[p(s,t,m-1)^2+p(t,s,m)^2]/2$ independent of $m$. The sparse forward map absorbs $\sqrt{f(s,t)}$ and the return uses its transpose. For the crossed term in $W$, let $t,l$ be the first intermediate spins on the right and left and $u$ the second. The coefficient after absorption is

$$
\sqrt{\frac{f(s,t)}{f(t,u)f(s,l)f(l,u)}}
\frac{z(s,l,m)z(l,u,m)z(u,t,m)
 +\frac12 p(s,l,m-1)z(l,u,m-1)p(t,u,m-1)
 +\frac12 p(l,s,m)z(l,u,m+1)p(u,t,m)}
 {z(s,t,m)} .
$$

Indeed contract the first and third vector indices of the three successive factors between $s$ and $t$. The remaining vector has only one magnetic table up to scale by multiplicity one. Its $z$ component gives the displayed sum over the contracted $z,+,-$ indices. Choose $m=s$ for $s=t$ and $m=0$ otherwise, so the denominator is positive. This fixes the two ladder orders and the signs in `cross`.

## 3. Checking the transfer spectrum and the moments

### A small positive-matrix test

The spectral count is the part that rules out missed modes. It works independently of the Lanczos iteration and of any residual reported by a numerical solver.

In the virtual space choose a positive diagonal $G$ dominating $T(I)$ in positive semidefinite order. Here $T(I)$ has multiplicity block $\sum_k b_{ik}b_{ik}^{\mathsf T}/(2i+1)$ times the magnetic identity. Use absolute row sums plus a positive grid increment. Define $\mathcal D(X)=G^{1/2}XG^{1/2}$. Then

$$
 -\mathcal D\preceq T\preceq\mathcal D
$$

as self-adjoint operators on Hilbert–Schmidt space. Indeed $\mathcal D^{-1}T$ preserves positive order and sends $I$ to at most $I$, hence contracts Hermitian matrices in operator norm by testing $-I\le X\le I$. It is similar to the self-adjoint $\mathcal D^{-1/2}T\mathcal D^{-1/2}$. Its real eigenvalues have Hermitian eigenmatrices by taking a nonzero Hermitian or skew-Hermitian part. This proves the asserted bounds by conjugation. The diagonal of $\mathcal D$ on maps between copies $i,j$ is $\sqrt{g_i g_j}$, invariant under exchange. We can round it further upward.

Fix a parity and angular block and a sign. Put all indices with diagonal bounds above $p$ first and write the signed transfer in blocks $A,B,B^{\ast},C$ in row order, using local names in this paragraph. Negating the off-diagonal $B$ alone is an orthogonal conjugation. Let $D$ be the diagonal bound on the remaining coordinates, $H=qI-D>0$ and $E=D-C\succeq0$. By completing the square, the number of signed eigenvalues above $q$ is the number of negative eigenvalues of $S=qI-A-B(H+E)^{-1}B^{\ast}$. A first lower bound is $M=qI-A-BH^{-1}B^{\ast}$. For arbitrary rectangular matrices $V,L$ of compatible sizes, put

$$
 U=EV,\qquad W=BH^{-1}U,\qquad P=V^{\ast}EV+U^{\ast}H^{-1}U .
$$

Then

$$
 S\succeq M+WL+L^{\ast}W^{\ast}-L^{\ast}P L.
$$

In minimizing the block quadratic in the second variable $y$ at fixed first variable $x$, replace $y^{\ast}Ey$ by $2\mathrm{Re}(y^{\ast}EVLx)-(Lx)^{\ast}V^{\ast}EVLx$, a lower bound by positivity. Minimize the remaining square with $H$. More explicitly the linear term becomes $-2\mathrm{Re}y^{\ast}(B^{\ast}-UL)x$, so its minimized contribution is $-(B^{\ast}-UL)^{\ast}H^{-1}(B^{\ast}-UL)$, together with the constant $-L^{\ast}V^{\ast}EVL$. Expanding gives the stated formula. Neither an exact solve nor invertibility of the proposed small $P$ is required for the inequality. Useful columns of $V$ approximate $(qI-C)^{-1}B^{\ast}x$ where $M$ looks negative.

In `count`, the checker may use either lower bound. Adding a positive matrix of rank at most $r$ and proving strict positivity by a checked Gram factor proves there are at most $r$ negative directions. If the small space is the full block, use $qI-A$ directly. If the full diagonal bound is already below $q$ there are no exterior modes. At no point does a candidate eigenbasis certify its own completeness.

### Exterior eigenvectors and a response estimate

Here simplicity, separation and inversion are all **within a single reduced block** of fixed spin $s$ and exchange parity $e$, at one magnetic component. Each scalar insertion preserves this block. Magnetic copies are restored only in the trace. There is no inversion across degenerate copies.

For each proposed column $x$ and real center $\theta$ use the measured norm and $\Vert Tx-\theta x\Vert$ to bound the distance to the spectrum by $\epsilon=\Vert Tx-\theta x\Vert /\Vert x\Vert$. The intervals are pairwise disjoint within a block and lie outside $[-q,q]$. Each certifies one eigenvalue, and the preceding two counts prove exhaustiveness and simplicity there. Let $\lambda$ be the corresponding exact eigenvalue. A lower bound $g$ on the distances both from $\theta$ and from $\lambda$ to all other eigenvalues is the minimum distance from the center to other centers and to $[-q,q]$, minus twice the maximal radius and a rounding allowance. The orthogonal component of $x/\Vert x\Vert$ has norm at most $\epsilon/g<10^{-4}$. Orient the exact unit eigenvector $y$ toward $x$. The code's bound `dx` on $\Vert x-y\Vert$ uses $1.02\epsilon/g$ plus the squared norm defect, since $\sqrt{2-2\sqrt{1-a^2}}\le1.02a$ in this range.

All residuals for this count use the proposed columns themselves with zero input error. The counts and intervals for **all** blocks give $\Vert T\Vert <1.005$. Only after establishing this fact do we use $1.01$ to propagate errors through further applications of $T$. The implementation interleaves these calculations to avoid storing all the blocks.

For an insertion on $l$ sites we use $\Vert \Phi_O\Vert \le\Vert O\Vert \Vert T\Vert ^l$ in Hilbert–Schmidt operator norm. For unit test matrices with singular value decompositions $X=\sum x_i |u_i\rangle\langle v_i|$ and $Y=\sum y_j |s_j\rangle\langle t_j|$, pair the word arrays $\langle u_i,A_a s_j\rangle$ and $\langle v_i,A_b t_j\rangle$ with weights $x_i y_j$. Cauchy–Schwarz with the physical matrix $O$ leaves two sums of squares, each a pairing of $T^l$ between positive matrices of Hilbert–Schmidt norm one. The bond spectrum is $-6,-5,-3,0,4$. Thus $\Vert B\Vert ,\Vert V\Vert ,\Vert W\Vert$ are bounded respectively by $9,81,162$. In replacing a column by its true unit eigenvector, the three quadratic forms change by at most $19,163,325$ times `dx` respectively.

Return to the insertion notation of Section 2. For a retained vector $y$ set $f=y^{\ast}By$, $A=\lambda I-T$ and $b=(B-fI)y$. The response is $C_y=b^{\ast}(A|_{y^\perp})^{-1}b$. For any proposed $z$, even for a negative eigenvalue,

$$
 \left|C_y-(2\mathrm{Re} z^{\ast}By-z^{\ast}Az)\right|
 \le 2|f|\ |z^{\ast}y|+\Vert b-Az\Vert ^2/g .
$$

Expand the quadratic at the exact solution on the complement. The inverse norm is at most $1/g$, and the component of $z$ parallel to $y$ accounts for the first correction. The proposals in `solve` are untrusted. In `block`, `az` encloses $(\theta I-T)z$. If $b_0$ is the center for $x^{\ast}Bx$ with radius $e_b$ and $\eta$ bounds $\Vert x-y\Vert$, the computed norm of $Bx-(\theta I-T)z-b_0x$ including its radius is enlarged by

$$
 9\eta+\epsilon\Vert z\Vert +e_b+19\eta+|b_0|\eta .
$$

This bounds $\Vert b-Az\Vert$. Add $18\eta\Vert z\Vert +\epsilon\Vert z\Vert ^2$ for representing the quadratic estimator on the trial column and energy, and bound $|z^{\ast}y|$ by the measured $|z^{\ast}x|$ plus $\eta\Vert z\Vert$. These are the terms in `dc`. For example, with $b=(B-fI)y$ and $z_\perp=z-y(y^{\ast}z)$, the residual on the complement is $b-Az_\perp=b-Az$. The difference between $C_y$ and $2\mathrm{Re} z_\perp^{\ast} b-z_\perp^{\ast}Az_\perp$ is exactly the quadratic form of the restricted inverse on that residual. This explains why the solver error enters quadratically even when the inverse is indefinite.

### Summing without high powers of a large matrix

For every retained eigenpair use the following contributions, each multiplied by $2s+1$. Here $k=N-4$.

$$
\begin{aligned}
 Z&:\ \lambda^N,\\
 Y&:\ N\lambda^{N-2}f,\\
 U&:\ N\lambda^k\big[\lambda^2\langle V\rangle_y+
       \lambda(\langle W\rangle_y+2C_y)+(N-3)f^2\big].
\end{aligned}
$$

To see this, the disjoint term between two eigenvalues has coefficient
$\sum_{j=0}^k\lambda^j\nu^{k-j}$. For equal arguments it is $(k+1)\lambda^k$, and otherwise it is $(\lambda^{k+1}-\nu^{k+1})/(\lambda-\nu)$. For two different retained vectors the two responses supply both ends, with the two possible orders included. For a retained vector paired with omitted ones only the second end is missing. Its absolute contribution before multiplying by $N(2s+1)$ is at most $162q^{k+1}/(|\lambda|-q)$ by the squared norm of $By$.

Let $d$ be the number omitted, $m$ the number of diagonal bounds above $p$, $r=\min(d,2m)$. By the diagonal domination, at most $m$ eigenvalues of either sign can exceed $p$ in magnitude. Thus the omitted absolute $k$-th power sum is at most $L=rq^k+(d-r)p^k$. For $Z$ and $Y$ add radii $q^2 L$ and $9NL$ respectively, before magnetic multiplicity. For two omitted modes bound the absolute geometric summand by the weighted mean of $|\lambda|^k$ and $|\nu|^k$ with weights $j/k$ and $1-j/k$. Each row and column of $B$ has squared norm at most 81. Including the coincident and adjacent bonds, the purely omitted part of $U/N$ is bounded by

$$
 [81q^2+162q+81(N-3)]L\le81NL .
$$

The code applies this even to blocks with no retained vectors. It checks $Z>0$ for each length. The two endpoint tests at every length use outward intervals for all three moments and exact rational coefficients. The common extra margin $10^{-8}$ is a test on the unnormalized polynomial with these particular tensors. The last trial has one eigenvalue $\lambda>0.9999$ with multiplicity one. All other moduli are below $0.99$, and the upper endpoint for its $f$ is below $-10^{-10}$. Therefore $Y/(NZ)$ tends to $f/\lambda^2<0$ on even rings by the first two trace formulas, which apply at every length. The variational principle and monotonicity of $E_N/N$ imply $x_N/N\le0$ for each fixed even $N$ by comparison with arbitrarily large trials. The large length in the lower-bound theorem also admits a direct finite check. For $N=4736$ the head eigenvalue is positive, so $Z\geq\lambda^N>0$. Every other transfer eigenvalue has modulus less than $0.99$. The insertion estimate $\Vert B\Vert \leq 9$ above and the trace formula give

$$
\frac{Y}{N\lambda^{N-2}}
\le f+9(1357^2-1)\left(\frac{9900}{9999}\right)^{4734}
< -10^{-10}+10^{-13}<0.
$$

The last power comparison is checked with integers in `measure`. The variational principle gives $x_{4736}<0$. This argument for the third Lean hypothesis needs no thermodynamic extrapolation.

## 4. Rounding and validation of the trial contractions

The trial part uses Euclidean balls and then dyadic intervals. We specify the arithmetic since an unverified eigensolver tolerance would be inadequate. Use ordinary CPU IEEE binary64, round-to-nearest, standard matrix products formed from binary64 products and sums in any order, allowing fused multiply-add. Do not substitute reduced-precision or fast approximate kernels. The arithmetic assumption concerns basic operations on the specified NumPy CPU build. No error assumption is made on eigenvalue routines, convergence of iterations, linear solves or Cholesky factorizations used to produce candidates.

Let $u=2^{-53}$ and $\gamma_k=ku/(1-ku)$. A sequence of $k$ relative roundings has product error at most $\gamma_k$ by expansion. Thus a conventional dot product of length $k$ has absolute error at most $\gamma_{2k}\sum|a_i b_i|$, including arbitrary association. For matrices, Cauchy–Schwarz gives Frobenius error $\gamma_{2k}\Vert A\Vert_F\Vert B\Vert_F$. The code rejects nonfinite norms or out-of-range candidates. Additive floors in the norm and radius formulas dominate underflow. For example even $2^{27}$ squared components each below $10^{-300}$ sum to a norm below $10^{-145}$. The final scalar radius padding is much larger than these floors.

For reproducibility, `run.py` checks the binary radix, significand length and default rounding mode, sets the numerical thread counts before importing NumPy, and enables exceptions on invalid operations, division by zero and overflow. These checks complement the arithmetic assumptions above. All final acceptance comparisons involving the small numerical lower bound are made after enclosing the floating results. There is no equality test against a reference numerical eigenspectrum.

### Gram and Schur inequalities

The absolute row sums for the small $T(I)$ blocks use Python integers and upward rounding to the $2^{-38}$ grid. Their entries are below two, so adding $10^{-12}$ after the square root of their products makes the diagonal bound outward. The leg entries are dyadic, at most two in modulus, with integer numerator at most $2^{20}$. Inner dimension is at most 65, so $bb^{\mathsf T}$ is exact after scaling, with integer dot sums below $2^{53}$. For $cI-bb^{\mathsf T}$ a proposed factor of Frobenius norm below 50 must give measured residual below $10^{-7}$. The multiplication error is at most $50^2\gamma_{130}$ up to norm inflation. Including subtraction and diagonal formation, $c+10^{-6}$ bounds the squared leg norm.

Angular coefficients use signed rational squares and integer square roots truncated at 90 bits. A nonzero `ang` has modulus at least $10^{-9}$, so this truncation followed by conversion to binary64 costs less than $1.13\cdot10^{-16}$ relatively. Each `panel` entry sums at most two products of modulus at most four and includes the orbit factor at most $\sqrt2$. The absolute allowance $2\cdot10^{-14}$ per entry covers the coefficient errors, products, sum and orbit scaling. There is no assumption on the accuracy of a computed eigenbasis of a panel.

In `Ball` the center has Frobenius norm bounded by `fn`, multiplied by $1+10^{-6}$ and padded, sufficient since the maximum number of entries is $2^{27}$ and $\gamma_{2\cdot 2^{27}}<3.1\cdot10^{-8}$. For centers with norm bounds $A,B$ and radii $a,b$, addition costs $a+b+2\cdot10^{-16}(A+B)$ and a product costs

$$
 a(B+b)+A(b+3\cdot10^{-16}kB).
$$

Here $k\le40000$ and $3\cdot10^{-16}k>\gamma_{2k}$. Every $q-D_i$ used in the large diagonal solve is above $0.08$ with ample room compared with rounding. Its inverse and inverse square root incur absolute errors below $10^{-13}$. Scaling costs $2\cdot10^{-13}$ times the center norm plus the enlarged scale times the old error. The inverse square root is below four. For $EV$ the application of the signed high block is enclosed by the transfer error below, using padded zero rows outside the high coordinates. The proposals $V,L$ and rank-update factors themselves are treated as exact binary numbers. To check positivity of a ball, subtract a positive diagonal margin, form the residual against a proposed Gram factor, and require its center norm plus radius to be smaller than the margin. The exact matrix must then be strictly positive. All radius updates are padded by a factor $1+10^{-6}$ and $10^{-100}$. The positive formulas between two paddings use fewer than 100 elementary scalar operations.

### Matrix-free action and insertions

For a given sector define $\beta$ as an upper bound on the Frobenius norm of the small scalar matrix with entries $|\alpha_{ij,kl}|\Vert b_{ik}\Vert \Vert b_{jl}\Vert$, using operator norms of legs. The squared angular coefficient and the leg bounds above suffice. The program proposes a norm bound and then checks $\beta^2\ge\sum_{ij,kl}|\alpha_{ij,kl}|^2\mu_{ik}\mu_{jl}$ using exact rational arithmetic, where $\mu$ denotes the dyadic squared-leg bounds. It requires $0<\beta<4$. If every path in the product has error bounded by $\epsilon$ times its scalar majorant times $\Vert X_{kl}\Vert_F$, the assembled result has error at most $\sqrt2\beta\epsilon\Vert X\Vert_F$. This follows by the triangle inequality and the scalar matrix norm bound, allowing $\sqrt2$ for keeping one output representative. Unpacking is an isometry before rounding.

Each of the two leg multiplications in `mat` has inner dimension at most 65. For the ordinary path a leg error is bounded by $\sqrt{65}\gamma_{130}<1.17\cdot10^{-13}$ times its operator norm times the input Frobenius norm. For the finer path split each input block into a high part and remainder. Its maximum entry is rescaled to $[2^{24},2^{25})$ in modulus when nonzero, then rounded to integers. The high matrix product is exact since $65\cdot 2^{45}<2^{53}$. Subtracting the nearest high part is exact by the factor-of-two subtraction rule, including zero separately. The remaining Frobenius norm is at most $65\cdot2^{-25}$ times the input norm. The low product error plus the final addition therefore costs less than $1.2\cdot10^{-16}$ on the same scale. In either case there are two leg products, at most four additions in each of the two angular sums, an angular factor with its rounding, and two orbit conversions. Allowing an additional $16u$ including the conversions and coefficient, then the $\sqrt2$ output factor, is covered respectively by $4\cdot10^{-13}\beta$ and $3.2\cdot10^{-15}\beta$ times the column norm. For a column already in a ball, add $1.01$ times its input radius.

`Col` carries one radius per column. Its explicit binary tree inner products have at most 16 additions per path after multiplication, so the coefficient $2.1\cdot10^{-15}$ exceeds $\gamma_{17}$. For addition or ordinary multiplication use $1.2\cdot10^{-16}$ times the sum or product of the center norm bounds. For scalar uncertainties, expand the product with its two first-order terms and their product. Sparse spin maps are diagonal weights on partial permutations. The code propagates the input radius with the enlarged maximum weight. Signed square roots of the nonzero weights and the final multiplication fit $3\cdot10^{-16}$ times the result norm. The mixed coefficient uses three 90-bit roots summed as integers before conversion, with absolute error bounded by $2\cdot10^{-16}$. The shift $K$ and its products use the indicated absolute errors, directly from one or two binary64 roundings.

The formulas after the column operations use explicit slack. The squared norm defect is below $10^{-6}$, so multiplying the residual by $1.00001$ covers normalization. The separation subtracts $10^{-13}$ in addition to the interval radii. The last radii are inflated by $1.001$ with additive $10^{-75}$, covering rounding in the remaining short sums and products of nonnegative bounds. Finally `I` converts centers and these radii to rational endpoints rounded outward to multiples of $2^{-112}$. It propagates powers by repeated squaring and products by all four corners. All endpoint signs and all subsequent scalar pressure tests are integer or rational comparisons.

## 5. A six-site thermal bound

Set $K_0=4.76124$, $b=23/4$, $H=1.029$, $q=0.939$, $y=0.94$. For every even $N\ge6$ and every $K\ge K_0$, the function `heat()` supplies the finite comparisons for

$$
 F_N(b;K)\le (H^N+q^N)
 \frac{1+2r/(1-s)}{1-r},
 \qquad r=e^{-0.01849N},\qquad s=e^{-0.037N}.
$$

Here $F_N(b;K)=\mathrm{Tr}\exp(-b(h_N+NK))$, with $h_N$ the periodic spin-two Heisenberg Hamiltonian at unit exchange. Increasing $K$ decreases this expression, so take $K=K_0$ throughout the calculation. We use the self-adjoint history operator $L$ of [Yuan, Li, Jiang and Ye, Section 3](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/paper/spin2-en.tex#L452-L590) at time $b$, including the per-site shift $K_0$. The following describes the required trace identities and the smaller calculation.

### Spin-zero estimate

For a real twist $\theta$ on the raising and lowering terms of the closing bond, the shifted partition function is $\mathrm{Tr}(L^N U_\theta)$. A spin $j$ copy of eigenvalue $\lambda$ contributes $\lambda^N\sum_{m=-j}^j e^{im\theta}$. In dimension $5^6$, take the weighted mean $A_6$ at angles $2\pi h/30$ with $(h,w)=(0,1),(6,12),(10,20),(12,12),(15,15)$ and denominator $60$. Each character has mean

$$
 1-j+\lfloor j/2\rfloor+\lfloor j/3\rfloor+\lfloor j/5\rfloor.
$$

Indeed its increment is $-1+\sum_{a=2,3,5}\mathbf 1_{a\mid j}$ for positive $j$. It is $1$ at zero and always nonnegative by integrality and the lower bound $(j-29)/30$. Thus the sum of sixth powers over all spin-zero eigenvalues is at most $A_6<1.87$.

The spatial history has ordered events of colors $x,y,z$ in $[0,b]$, with Lebesgue measure on each simplex and counting measure on colors. At a physical site the kernel traces the chronological word of $iS^\alpha$ from the merged neighboring histories and includes $e^{-bK_0}$. Rotation of one history at a seam inserts the twist. Integration interleaves the bond events in all orders, giving the exponential series because a matched pair contributes $-S^\alpha\otimes S^\alpha$. Factorial simplex volumes ensure square integrability. Time reversal fixes the factors $iS^\alpha$ in a real basis, and the merge is symmetric.

Use the same construction for a boundary function $f$, tracing $iC^\alpha$ at its events and $e^{-uQ}$ across every interval of duration $u$, including the end intervals. The auxiliary spins, with repetitions, are $0,0,1,1,1,2,2,2,3,3,4$. The arrays in the code specify real symmetric reduced coefficients divided by $10^7$. The search started by retaining the lowest $Q$ modes of each spin in the [137-dimensional witness](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-01_yuand17_ad16b1b8/workers/bootstrap/covariant137.json), then optimized the 49-dimensional trial by varying its reduced coefficients. The verification uses these final integers directly. The spin coupling follows the [reference implementation](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/coupling.py). The scalar $Q$ only connects equal spins. The vector $C$ connects spins $i,k$ with $|i-k|\le1\le i+k$. Its $z$ entry at magnetic weight $m$ is its reduced coefficient times

$$
 Z_{ik}(m)=
 \begin{cases}m&i=k,\\
 \sqrt{\max(i,k)^2-m^2}&i\ne k.
 \end{cases}
$$

Take $C^+=[C^z,J^+]$, $C^-=(C^+)^{\ast}$. The ladder relations give $[J^+,C^+]=0$ and $[C^+,J^-]=2C^z$ on each allowed block. Thus $f$ is rotation invariant. In the conventional time reversal $|j,m\rangle\mapsto(-1)^{j-m}|j,-m\rangle$ followed by conjugation, $Q$ and $iC^\alpha$ are fixed. Hence $f$ is real. Interleaving the two boundaries with $c=0,1,2$ physical sites gives

$$
 M_c=e^{-b(3+K_0)}\langle f,L^c f\rangle
 =\mathrm{Tr}e^{-b(Q_L+Q_R+V_c+3+(1+c)K_0)},
$$
$$
 V_0=\mathbf C_L\cdot\mathbf C_R,\quad
 V_1=(\mathbf C_L+\mathbf C_R)\cdot\mathbf S_1,\quad
 V_2=\mathbf C_L\cdot\mathbf S_1+\mathbf S_1\cdot\mathbf S_2+\mathbf S_2\cdot\mathbf C_R.
$$

The code bounds $M_0,M_2$ from above and $M_1$ from below. It verifies that the upper endpoint of $M_2-(H+y)M_1+HyM_0$ is below $-10^{-5}$. The exact combination is a positive multiple of the quadratic form of $(L-HI)(L-yI)$ on the rotation-invariant vector $f$. By the spectral theorem, the comparison $M_2-(H+y)M_1+HyM_0<0$ forces a spin-zero eigenvalue in $(y,H)$. Put $z=\lambda^6$ for this eigenvalue. Since $N/6\ge1$, the sum of spin-zero $N$-th powers is at most $z^{N/6}+(1.87-z)^{N/6}$. This function is convex and symmetric about $1.87/2$. A maximum on $[y^6,H^6]$ occurs at $H^6$, since $H^6+y^6>H^6+q^6>1.87$. For $N=6$ the endpoints tie. Using $1.87-H^6<q^6$ gives $H^N+q^N$. Neither the identity of the selected eigenvalue nor its position in the ordered list has to be guessed.

### Recovering nonzero spins

Set

$$
 W_j=\frac{1}{2\pi}\int_0^{2\pi} F_N(b,\theta;K_0)e^{-ij\theta}\ d\theta.
$$

The power-sum formula in Section 1 expresses these coefficients as sums of even powers. They are nonnegative, $W_{-j}=W_j$, and $W_0-W_1$ is the spin-zero sum. Distribute the complex twist $\theta-iNu$ equally among the bonds by a diagonal similarity. The Hermitian part of the twisted Hamiltonian differs from the real-twist one by the transverse sum times $\cosh u-1$. A real bond phase is removed by a unitary rotation when computing the single-bond norm. The transverse operator in magnetization zero has off-diagonal entries $2,3,3,2$ and spectrum $0,\pm2,\pm\sqrt{22}$. For $|m|=1,2,3,4$, the sums of squared superdiagonal entries are $21,12,4,0$. Each bounds the squared norm because nonzero eigenvalues occur in opposite pairs. The inequality $|\mathrm{Tr}e^A|\le \mathrm{Tr}e^{(A+A^{\ast})/2}$ follows by the Lie product formula and Schatten Hölder, since the anti-Hermitian factor is unitary. The finite matrix exponential trace is entire and $2\pi$-periodic in the angle. Translate the contour to $\theta-iNu$ for $j\ge1$. The side integrals cancel, and the Fourier factor supplies $e^{-Nuj}$. The preceding trace inequality and Weyl's eigenvalue bound give

$$
 |F_N(b,\theta-iNu;K_0)|\le
 e^{Nb\sqrt{22}(\cosh u-1)} F_N(b,\theta;K_0).
$$

Averaging over the real angle gives, at $u=0.037$,

$$
 W_j\le e^{N[b\sqrt{22}(\cosh u-1)-uj]} W_0\le r s^{j-1}W_0.
$$

Here the angular average of $F_N(b,\theta;K_0)$ is $W_0$, and $\sqrt{22}<4.691$, $\cosh u\le(1-u^2/2)^{-1}$. Therefore $(1-r)W_0\le W_0-W_1$ and $F_N\le (1+2r/(1-s))W_0$, proving the estimate.

### Matrix construction

The six-site calculation uses digits $a_i=m_i+2$ and a sublattice sign so the real zero-twist hops are negative. Spread the twist over the six bonds. In momentum $k$ modulo six, a rotation orbit of period $d$ occurs when $6\mid kd$. A hop from a representative raising $p$ and lowering the neighbor $q'$ in direction $\sigma=\pm1$, ending at rotation $\ell$ of an orbit of period $d'$, has entry

$$
 -\sqrt{\frac{(4-p)(p+1)q'(5-q')d}{4d'}}
 \exp\left(2\pi i\ \frac{\sigma h+30k\ell}{180}\right).
$$

The factor $\sqrt{d/d'}$ comes from orbit normalization. The diagonal sums $(a_i-2)(a_{i+1}-2)$. Spin reversal with complex conjugation pairs $(m,k)$ with $(-m,-k)$ at the same angle. For $h=0$, conjugation alone also pairs $k$ with $-k$. The weighted dimensions sum to $5^6$ at each twist.

For the auxiliary Hamiltonians, append a physical spin two to the right side if $c\ge1$ and to the left side if $c=2$. Couple each enlarged side first, then couple the two sides to total spin $J$. The scalar side energy is $Q$ plus the boundary exchange when enlarged. Its exposed vector is $C$ on a bare side and the physical end spin on an enlarged side. The function `dot` evaluates their scalar product at total magnetic weight $J$ using $Z\otimes Z+(P\otimes P^{\ast}+P^{\ast}\otimes P)/2$, where $P=[Z,J^+]$. The reduced coefficient of the exposed spin on an enlarged side is its $z$ matrix entry at $m=j$ for equal output and input spins $j=k>0$, at $m=0$ for $|j-k|=1$, divided by $Z_{jk}(m)$. The vector transformation law fixes the remaining entries. For $c=0,2$ interchange of the two sides contributes the coupling phase $(-1)^{i+j-J}$ for side spins $i,j$. Use normalized exchange eigenstates. Keeping only one orientation on the row of orbit size $d$ and both on the column of size $l$ gives the factor $\sqrt{d/l}$ with the indicated sign. Each reduced trace has multiplicity $2J+1$, totaling dimensions $49^2\ 5^c$.

In `cg`, for spins $i,j$ use the basis $|i,r-i\rangle/\sqrt{\binom{2i}r}$ on the first factor, and likewise on the second. For $u=i+j-J$ the highest-weight array has coefficient $(-1)^b\binom ub$ at $r=2i-b$, second digit $2j-u+b$. The raising terms cancel in pairs. Each lowering multiplies by the old digit and subtracts one from it. Convert to the orthonormal basis and normalize by taking signed square roots of the exact rational proportions of squared norms.

### Rounding and spectral counts

Matrix entries are integers divided by $B=2^{39}$. A six-site row has at most twelve hops of modulus below eight and diagonal contribution of modulus at most 24, so the integer accumulation fits in signed 64 bits. Auxiliary matrix entries use Python integers until assignment. For the physical phases the given rational value of $\pi$ is within $10^{-20}$, for example by Machin's identity with 18 terms of each alternating arctangent series. The 54-term sine and cosine calculation on the $S=2^{110}$ grid incurs at most $7^{54}/54!$ from the exponential Taylor remainder and $54 e^7/S$ from internal flooring, plus the angle error below $10^{-18}$. Each hop is within $2/B$ per coordinate after rounding. With at most twelve hops per entry, realification and triangular copying preserve an entry error below $24/B$. Auxiliary grid operations use exact integers. Every root or reduced input coefficient is within $1/S$ before subsequent products, including the normalized coupling coefficients. For clarity, all spins are at most 12, so ladder factors and $Z$ are bounded by 13, normalized couplings by 1. A ladder commutator entry has error below $100/S$ and modulus below 400. Each angular dot has at most 25 terms in each of three sums, giving error below $10^9/S$ by telescoping products. The exposed spin reduction divides by a positive integer and has error below $10^4/S$ and modulus below 100. Every reduced entry sums at most two orientations with two side energies and a dot product each. Allowing $10^{20}/S$ before final rounding bounds the entry error by $2/B$. Thus assembly perturbs the spectrum by at most $1024\cdot24/B$.

The eigensolver only proposes dyadic centers and a basis. The residual and Gram products use integer-valued binary64 operands with ordinary CPU dot products, exact because all absolute partial sums are below $2^{53}$. For a complex block $X+iY$ we use its symmetric realification. With $V$ the stacked real and imaginary parts, $iV$ corresponds to swapping halves and negating the new first half. Realification commutes with this orthogonal rotation, so one set of residual columns and one block row of the Gram matrix suffice for the doubled basis. Realification duplicates every eigenvalue, as does doubling the candidate diagonal. The heat sum therefore counts the original list of complex-block centers once, before the physical sector multiplicities.

Each integer is split as $2^{21}h+l$ with $|l|\le2^{20}$. In `heat.trace` these statements apply to the integers before division by $B$. The matrix high part has absolute row sums at most $256\cdot2^{18}+1024$ and its high diagonal-energy counterpart has modulus at most $128\cdot2^{18}$. The basis high part is bounded entrywise by $2^{19}$. With dimension at most $1024$ these bounds give absolute sums at most $2^{50}$ in each unscaled product. The residual combines the high, mixed and low products by two successive shifts of 21 bits, each with magnitude below $2^{29}$ before shifting. These operations stay exact, including the energy subtraction. The full high-part Gram defect after dividing by $2^{36}$ has entries below $2^{-13}$, hence norm below $1/8$. Restoring the low part changes the basis by at most $1024/2^{19}$ in Frobenius norm, so its least singular value exceeds $0.9$.

Let $V$ now denote the complete rounded basis after rescaling, $D$ its energy diagonal, $A$ the assembled rescaled Hermitian matrix. The test gives $\Vert AV-VD\Vert_F\le1024\cdot 2^{46}/B^2=2^{-22}$. In $V=UP$ with $U$ orthogonal and $P$ positive, put $E=U^{\ast}AU-D$. Then $EP+PE=U^{\ast}(AV-VD)+(AV-VD)^{\ast}U$. Diagonalizing $P$ gives $\Vert E\Vert_F\le 2^{-22}/0.9$. Including assembly error is covered by the radius $2^{-21}$ in every sorted eigenvalue, by Weyl. This includes all multiplicities.

Finally, for $T=2^{45}$ and $|x|\le64$, bound $e^x$ between $(1+x/T)^T$ and $(1-x/T)^{-T}$ by integer division and 45 outward squarings at denominator $2^{80}$. For $x<-64$, the interval $[0,2^{-80}]$ suffices since $e^4>32$. The endpoint tests then compare exact integers or rationals.

## 6. From a finite trace to a positive gap

Keep the same $K$ throughout. With $J=1$ we have $a_n=-E_n-nK$ and $F_n(t)=\mathrm{Tr}\ e^{-t(h_n+nKI)}$. For even $n\ge4$ use the two power sums from Sections 2 and 3 of [The periodic spin-two Haldane gap](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/paper/spin2-en.tex). The physical ground is simple, the next energy has at least three copies and its gap is at least $2/n$. At fixed $t>0$, $F_n(t)=\sum_i\rho_i(t)^n$ with nonnegative moduli and at least three copies of the second modulus. The shift changes neither gap nor normalized weights.

Fix $n_0=296$. We show that the following conditions, together with the finite comparisons in `tail`, imply the uniform result.

$$
a_{n_0}\le\frac{1}{15n_0},\qquad a_{16n_0}\ge0,\qquad
F_{n_0}(t)\le e^{t/(15n_0)}(1+5000e^{-2t/n_0})\quad(t\ge 5.07n_0).
$$

The first two conditions were proved in Sections 2–3. The second uses the direct estimate at $N=4736$. We derive the third next. Calculations beyond $n_0$ use only scalar inequalities.

### From the short-time estimate

All bounds in this step use the same shift $K$ after the monotone comparison of Section 5. That section supplies $F_N(23/4)\le \mathcal H_N$ with

$$
\mathcal H_N=\left(1.029^N+0.939^N\right)\frac{1+2r/(1-s)}{1-r},
\qquad r=e^{-0.01849N},\quad s=e^{-0.037N}.
$$

For $n_0=296$ one needs only $\mathcal H_{296}<4800$. The damping inequality below gives a coefficient of $e^{-2t/n_0}$ bounded above by

$$
\mathcal H_{296}e^{23/592}<4800\cdot\frac{592}{569}<5000.
$$

Here $e^x\le 1/(1-x)$ for $0\le x<1$. For orientation, the rational upper bound computed for $\mathcal H_{296}$ rounds upward to $4790.818262$ on the $10^{-6}$ grid. The code tests the rational bound before display rounding. No smaller-chain energy estimate enters this part of the proof.

### Selecting an initial rectangle

If $F_n(T)\le H$ and $a_n\le D$, then for $t\ge T$ put $c=e^{-2(t-T)/n}$. Indeed the normalized trace $R_n(t)=e^{-ta_n}F_n(t)$ has ground contribution one and $R_n(t)-1\le c(R_n(T)-1)$ by the physical gap $2/n$. Multiplication by $e^{ta_n}$ gives a bound increasing in $a_n$ in both terms, hence

$$
F_n(t)\le(1-c)e^{ta_n}+cH e^{(t-T)a_n}
 \le e^{tD}\big[1+c(He^{-TD}-1)\big].
$$

At $T=23/4$, substitute $D=1/(15n_0)$ and $H=\mathcal H_{296}$. The coefficient $(He^{-TD}-1)e^{2T/n_0}$ is at most $He^{23/592}<5000$. Since $5.07n_0>T$, this proves the last condition. In each row assume $a_n\le A/n$ and $F_n(t)\le e^{tA/n}(1+v e^{-2t/n})$ for $t\ge n\cdot\mathrm{first}$. Start at $(n,A,v,\mathrm{first})=(n_0,1/15,5000,5.07)$. Use the following dimensionless parameters.

| $d$ | $\tau$ | $b$ | $m$ |
| ---: | ---: | ---: | ---: |
| 0.0945 | 5.07 | 5.4 | 15 |
| 0.115 | 3.5 | 4.3 | 15 |
| 0.128 | 2.66 | 3.5 | 13 |
| $2A$ | 2.19 | 3.1 | 12 |

Set $D'=(2A-d)/n$ and $V=e^\tau[e^{\tau d}(1+v e^{-2\tau})^2-1]$. At time $\tau n$, the spatial sum gives $F_{2n}\le F_n^2\le e^{\tau nD'}(1+Ve^{-\tau})$. If $a_{2n}<D'$, apply the damping inequality and continue at $(2n,4A-2d,\lceil V\rceil,\tau/2)$, using any larger certified integer for the ceiling. The last such continuation is excluded by $a_{16n_0}\ge0$.

Otherwise $a_{2n}\ge D'$. This gives $R_{2n}(\tau n)-1\le Ve^{-\tau}$, and cooling with gap $1/n$ gives $R_{2n}(bn)-1\le Ve^{-b}$. In particular $T$ below is $R_{2n}(2B)/R_{2n}(B)^2$ with numerator at least one. At $(w,B)=(n,bn)$ this proves bounds for the two purities

$$
T=\frac{F_{2w}(2B)}{F_{2w}(B)^2}\ge(1+Ve^{-b})^{-2}=:p,\qquad
S=\frac{F_{2w}(2B)}{F_w(2B)^2}\ge\frac{e^{-2bd}}{(1+v e^{-4b})^2}=:s.
$$

The second inequality retains $e^{2BD'}$ in the numerator. Equality in the energy test is included.

### Finite transport

The two probability lists at $(w,B)$ are the normalized Gibbs weights at time $B$ on the ring of length $2w$, and the normalized spatial weights $\rho_i(2B)^w/F_w(2B)$. Their second power sums are $T$ and $S$, respectively. For either normalized list let $P_k=\sum_i b_i^k$ with largest entry $x$. In space use $P_2\le x^2+(1-x)^2/3$ and require a lower bound $l>1/4$ on $P_2$. Then $x\ge P_2>1/4$, so invert on the increasing branch. In time use $P_2\le x^2+hx(1-x)$ with $e^{-B/w}\le h\le1$ from the gap on $2w$. In both cases obtain $x\ge1/(1+u)$ by solving $l(1+u)^2=1+hu$, where in space $h=u/3$ with $0\le u\le3$. For $1\le j\le2$ we have

$$
\frac{P_{2j}}{P_2^j}\ge\frac{1+uh^{2j-1}}{(1+uh)^j}=:C_j,\qquad
\frac{P_{2j}}{P_j^2}\ge\frac{1+uh^{2j-1}}{(1+uh^{j-1})^2}=:A_j.
$$

Indeed sample $b_i$ with probabilities $b_i$. For $k\ge1$ the resulting moment of order $k-1$ is $P_k$. At fixed actual mean $P_2$, replacing the tail by its conditional mean $y=(P_2-x^2)/(1-x)$ decreases convex moments and increases concave ones. Decreasing $x$ to the equality solution at that mean brings both endpoints closer, since $(1-x)y'=y-2x\le0$ and $y\le x$. For clarity, write $x_0=1/(1+u)$ with $u$ first evaluated at the actual mean. The two-point law supported on $hx_0,x_0$ with masses $1-x_0,x_0$ has that same mean, and both points lie in $[y,x]$. The chord of a convex function through the outer endpoints dominates the function on the inner interval. For a concave function the inequality reverses. Apply this observation to powers $2j-1$ and $j-1$ to get

$$
 P_{2j}\ge\frac{1+uh^{2j-1}}{(1+u)^{2j}},\qquad
 P_j\le\frac{1+uh^{j-1}}{(1+u)^j}.
$$

Both ratios follow by division at the actual mean, before relaxing it. A singleton follows directly. Upper bounds on $u$ work because each right side decreases with $u$. At fixed $h$ use $(1+au)/(1+bu)^c$ with $a\le b$ and $c\ge1$. For $h=u/3$ use $(1+3z^c)/(1+3z)^c$ with $z=h^2$ or $h^j$ in $[0,1]$.

Increasing width by factor $j$ gives $(p^j C_j(s),A_j(s))$. Indeed $F_{2jw}(2B)/F_{2w}(2B)^j=P_{2j}/P_2^j$ for the spatial list, while $F_{2jw}(B)\le F_{2w}(B)^j$. These two statements give the new lower bound on $T$. The new spatial probabilities are the old ones raised to power $j$ and divided by $P_j$, so their purity is exactly $P_{2j}/P_j^2$. Increasing time interchanges the roles of $p,s$. First increase width alone to the even integer nearest $mn/10$, breaking ties upward. Then keep $z=B/w$ fixed and take $W$ nearest even to $31w/30$, $j=W/w$. To bound the next $T$, widen then cool. For the next $S$, cool then widen. Thus

$$
p'=A_j\big(p^j C_j(s)\big),\qquad s'=A_j\big(s^j C_j(p)\big).
$$

Use the time cap $e^{-z}$ in $C_j(p)$ and $e^{-z/j}$ in the outer $A_j$ for $p'$. Each branch reaches $\min(p,s)\ge301/363$ at some width $w$ and time $w\le B\le120000$.

The exact checks reach the following terminal rectangles. The first column identifies which of the four comparisons supplies the initial rectangle. The two paths used to bound $p'$ and $s'$ have the same final dimensions.

| Initial $n$ | Joint steps | Terminal $w$ | Terminal $B$ |
| ---: | ---: | ---: | ---: |
| 296 | 102 | 12574 | $226332/5$ |
| 592 | 73 | 9754 | $419422/15$ |
| 1184 | 63 | 12136 | $1796128/55$ |
| 2368 | 54 | 16712 | $306698624/7105$ |

### Exact doubling forever

Write $P(q)=(1+q^2/3)/(1+q)^2$, decreasing on $[0,3]$. Both lists now have purity at least $P(1/10)=301/363$. In this paragraph $C_j$ and $A_j$ take a lower purity bound as input and use the multiplicity inversion. Substitution gives, for $1\le j\le2$,

$$
 P(q)^j C_j(P(q))=\frac{1+3(q/3)^{2j}}{(1+q)^{2j}}\ge(1+q)^{-4},
 \qquad A_2(P(u))=P(u^2/3).
$$

These formulas extend to $q=0$ or $u=0$ by continuity. The first formula bounds the purity in the direction transverse to the change of length or time. The second describes squaring and renormalizing in the direction of the change. Use multiplicity in both directions. For $q\le1/10$, the intermediate purities in the simultaneous doubling step are at least $(1+q)^{-4}=:l$. The inverse at $l$ is $(1-l)/(l+\sqrt{(4l-1)/3})\le3q$ since $l\ge(10/11)^4$, $1-l\le4q$ and the denominator exceeds $4/3$. Squaring in the other direction gives both new purities at least $P(3q^2)$. Thus $q_i=(3/10)^{2^i}/3$ works at $(2^iw,2^iB)$.

The same width-only bound $(1+q_i)^{-4}$ holds for every even physical length between $2^{i+1}w$ and $2^{i+2}w$ at time $2^i B$. Take $j=L/(2^{i+1}w)$ in the first formula. The physical length $L$ is even, and no value of $F_{L/2}$ is needed. Thus this covers $L\equiv2\pmod4$ as well. The largest Gibbs probability $p_0$ dominates the thermal purity, so $p_0\ge(1+q_i)^{-4}$. At least three first excited states give $3e^{-2^iB\delta_L}\le p_0^{-1}-1$. Consequently

$$
 e^{-2^iB\delta_L}\le\frac{(1+q_i)^4-1}{3}\le2q_i\le e^{-2^i}.
$$

Here $((1+q)^4-1)/q$ is increasing and is below 6 at $q=1/10$, and $3/10<1/e$ since $e<3$ by the exponential series. Taking logarithms gives $\delta_L\ge1/B\ge1/120000$. For earlier lengths $2/L\ge1/w$ suffices.

### Arithmetic

`eu(x)` rounds $(1-x/2^{64})^{-2^{64}}$ upward by directed squaring, an upper bound on $e^x$ by $1+y\le e^y$. `rp(x,j,up)` rounds the exponent on the $2^{-52}$ mesh towards the requested bound, reversing direction below base one. It evaluates the resulting binary power on a $2^{-104}$ grid by directed products and integer square roots. For an upper square root it adds one grid unit. All inputs to the purity inverse are rational. The checker verifies the inverse comparison after substitution and floors each returned lower bound on a $2^{-64}$ grid.

## 7. The upper endpoint

Uniqueness implies translation invariance of all ground-state expectations, even if translation acts on the ground vector by a phase. In the normalized singlet ground state define $t_N=-E_N/N$ and $g_j^{(N)}=(-1)^j\langle\mathbf S_0\cdot\mathbf S_j\rangle$. The trial limit in Section 3 gives $t_N\ge K$, and the minimum bond eigenvalue gives $t_N\le6$. For any finite real coefficients $f_i$ take the excitation $O\psi_0$ with $O=\sum f_i S_i^z$. It is orthogonal to the ground by spin symmetry. Its norm squared is $\sum_{ij} f_i f_j\langle\mathbf S_i\cdot\mathbf S_j\rangle/3$. On each bond, $[O,[h_{ij},O]]=-(f_i-f_j)^2(S_i^x S_j^x+S_i^y S_j^y)$ with $h_{ij}=\mathbf S_i\cdot\mathbf S_j$. The exact excess-energy numerator $\langle O(h_N-E_N)O\rangle=\frac12\langle[O,[h_N,O]]\rangle$ is therefore $t_N\sum_i(f_i-f_{i+1})^2/3$, by rotation invariance on each bond. Hence

$$
 \delta_N\sum_{ij} f_i f_j\langle\mathbf S_i\cdot\mathbf S_j\rangle
 \le t_N\sum_i(f_i-f_{i+1})^2 .
$$

This remains true if the trial vanishes. A single site gives $\delta_N\le t_N/3\le2$. Pass to a subsequence achieving the limsup $D$ and take a diagonal subsequence on which all fixed-distance correlations converge to $g_j$, with $g_0=6$ and $t=g_1$.

Across two opposite bonds the ground coefficient matrix $C$ in reflected time-reversed bases can be chosen positive. The Hamiltonian acts on matrices as $AC+CA-\sum_{i,\alpha} S_i^\alpha C S_i^\alpha$ with the two end sites in the sum. It preserves adjoints, so take a Hermitian ground matrix. Replacing it by its absolute value preserves the interior energy and cannot increase either boundary contribution, by expanding the signed products of eigenvalues in its eigenbasis. For sites indexed inward from a cut the matrix $g_{i+j+1}^{(N)}$ is the Gram matrix of the triples with components $v_{i,\alpha}=(-1)^i C^{1/2}S_i^\alpha C^{1/2}$. It follows that $\mathcal L(x^j)=g_{j+1}$ is nonnegative on squares of real polynomials.

For a polynomial $P$, the nonnegative sequence $\mathcal L(x^{2k}P^2)$ is bounded since $|g_j|\le6$. Cauchy–Schwarz makes it log-convex, so its second term cannot exceed the first. A strict increase would force geometric growth, and a zero first term forces a zero second. Therefore $|\mathcal L(xP^2)|\le\mathcal L(P^2)$. For $0<r<1$, $A_r=\sum_{k\ge0}r^k g_{k+1}$ and any real $u$, summing the absolutely converging geometric series gives

$$
 A_r-2ut+u^2(t-rg_2)
 =\sum_{k\ge0}r^{2k}\mathcal L\big((1+rx)[x^k(1-u(1-rx))]^2\big)\ge0.
$$

In the excitation take $f_j=(-r)^j$ for $0\le j\le m$ and zero elsewhere. First send $N$ along the subsequence at fixed $m$, then let $m\to\infty$. The autocorrelation at lag $k$ divided by $\sum f_j^2$ tends to $(-r)^k$ and is bounded by $r^k$ in modulus. By dominated convergence we can sum over lags. Including both ends of the support, the ratio $\sum_j(f_j-f_{j+1})^2/\sum_j f_j^2$ tends to $2(1+r)$ by expanding the square. This gives $D(6+2rA_r)\le 2(1+r)t$.

For three spins let $j=0,\ldots,4$ be the total spin of the outer two. Their exchange is $[j(j+1)-12]/2$ and the minimum of twice the sum of the two other exchanges is $|j-2|(|j-2|+1)-j(j+1)-6$. Adding gives at least $-16$ in each case, so $g_2\ge4t-16$. Insert the lower bound for $A_r$ above and take $r\uparrow1$ without assuming convergence of the correlations' unweighted sum. For $u=K/(16-3K)$ this gives

$$
 D[6-32u^2+(4u+6u^2)t]\le4t .
$$

The bracket is positive at $K$ and increasing, with negative constant term. Thus the ratio decreases for $t\ge K$, and the final rational check gives

$$
 \limsup_{N\to\infty,\ N\ {\rm even}}\delta_N
 \le\frac{4K}{6+2K^2/(16-3K)}\le0.587493286.
$$

Combining with the uniform lower bound proves the claimed enclosure.
