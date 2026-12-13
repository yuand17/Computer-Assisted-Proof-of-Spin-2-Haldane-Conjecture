# Independent numerical checks for the periodic spin-two gap

This note describes the [numerical checker](README.md) for the four inputs of the theorem `SpinTwoRing.periodic_gap`. The mathematical reference is [The periodic spin-two Haldane gap](../paper/spin2-en.tex), especially Sections 2–5 and Appendix A. The program checks finite inequalities. The separate Lean project proves the implication from the explicit Hamiltonian and the four weak inequalities to a strict uniform bound on the periodic gap.

## Conventions and results

Use $J>0$, $h_n=H_n/J=\sum_i\mathbf S_i\cdot\mathbf S_{i+1}$ with one bond per site including the closing bond, and $\mathbf S_i^2=6I$. All finite decimals used as cutoffs are rational. Put $K=4.76124821542906$, $G_n=h_n+nKI$, $x_n=\min\mathrm{spec}(G_n)$ and $F_n(t)=\mathrm{Tr}\exp(-tG_n)$. The trace includes all $5^n$ states. The shift is applied once per site.

| Input proved | Quantitative check |
| --- | --- |
| $F_{224}(8)<67.3$ | The upper bound is $67.119056810$. |
| $x_{224}>-0.00132$ | At the incoming and outgoing endpoints the quadratic form is bounded above by $-3487934$ and $-20093$, in units of $10^{-12}$. |
| $x_{312}>-0.000261$ | The two upper bounds are $-7101494$ and $-23113$ in the same units. |
| $x_{2496}<0$ | The unfiltered trial has shifted Rayleigh quotient below $-2.69604\times10^{-11}$. A second integer test gives an upper bound of $-2.6569120783\times10^{-11}$ on $x_{2496}$. |

All 66 endpoint signs passed. Quadratic-form margins refer to the unnormalized trial at the specified length. They change upon rescaling the trial.

## Reproduction and inputs

On Linux, enter the directory containing `full_check.py` and run the following commands with a new output directory. Requirements include Python 3.11 or later, NumPy, SciPy, a C++20 compiler with OpenMP, LP64 BLAS/LAPACK, Bash and GNU time. The [numerical guide](README.md) describes the runtime options.

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B full_check.py results --jobs 24
~~~

Only a successful run creates the file `results/OK`. Inspect the stage logs and `results/endpoints.json` for the measured intervals. A CPU-only run used Python 3.11.5, NumPy 1.24.3, SciPy 1.11.1, GCC 11.4.0 and MKL on a Xeon Gold 6148. It took 19 minutes 19 seconds with 24 threads allocated. The sum of process resident sizes sampled every ten seconds peaked at about 12.81 GiB. The measured peak depends on scheduling.

The seven JSON inputs are byte-identical to files in the [reference computational supplement](../paper/spin2-verification.zip). The candidate columns came from a new execution of its solver. There are 37 intermediate proposals, eight ordinary long-trial proposals and 38 long-trial response proposals. Numerical accuracy of a proposal is checked after it is chosen. The checker uses no recorded moment bounds, action tables, Gram residuals, eigenvalue counts or derivative enclosures from the solver. The stationary witness has a separate integer verifier. Hashes identify inputs and code. Acceptance rests on the inequalities computed from them.

The logical prerequisites are important. Section 2 proves that the full finite-size gap is at least $2/n$ in exchange units. Section 3 gives a common spatial power-sum representation for all allowed lengths at each fixed positive temperature parameter. It implies monotonicity of $x_n/n$ by power-norm comparison followed by the zero-temperature limit at two fixed sizes. These statements precede the four-input recursion. The thermal calculation further uses the history operator, its rotation decomposition and the imaginary-twist estimate in the paper.

## Thermal trace

For the eight-site calculation, all physical words are grouped into translation orbits at each magnetization. The momentum transform sums over every source word with its own phase. Each hop is computed from the exact spin-two ladder factors. The phase is a power of a primitive 240th root of unity, enclosed using $\cos36^\circ=(1+\sqrt5)/4$, the angle difference $60^\circ-36^\circ$ and four half-angles. Short orbits contribute precisely when their period times the momentum index is divisible by eight. All 33 magnetizations are included for each of five twists, giving 1,250 nonempty blocks. At each angle their dimensions sum to 390,625.

For the auxiliary Hamiltonians the only trial input is the 137-dimensional boundary data. The highest vector of each coupled representation is built by annihilation under total raising. The terminal spin is determined by highest-state diagonal elements for equal spins and raising elements for adjacent spins. Equal halves are split by exchange parity. The dimensions, after restoring $2s+1$ magnetic copies, are 18,769, 93,845 and 469,225 for zero, one and two physical sites. A separate check reconstructs the trace and squared trace in the original magnetic basis.

Let $A$ be an exact Hermitian block of dimension $d\le5000$ and $G$ its rounded center on the grid $2^{-50}$. Directed $2^{-128}$ intervals bound the real and imaginary parts of every entry within one final grid unit of that center. Consequently $\Vert A-G\Vert\le\eta=10000\cdot 2^{-50}$. For each of $k$ proposed energies $\xi$, an integer vector test gives

$$
\Vert v\Vert^2\ge\tfrac12,\qquad
\sqrt2\ \Vert(G-\xi I)v\Vert+\eta<10^{-10}.
$$

The intervals with that radius are disjoint within each block, so they contain at least $k$ eigenvalues with multiplicity. Independently, on a $2^{-23}$ grid a matrix $Z$ with $k$ columns and a factor $L$ verify

$$
\Vert G-\tau I+16ZZ^{\ast}-LL^{\ast}\Vert_\infty\le\rho .
$$

The Hermitian residual has operator norm at most its maximum absolute row sum. On $\ker Z^{\ast}$ the exact matrix is therefore bounded below by $\tau-\rho-\eta$. This subspace has codimension at most $k$. All proposed intervals end strictly below this threshold, so the remaining eigenvalues are bounded below by it. This argument needs neither a complete numerical eigensolve nor a condition number for $Z$.

The physical threshold exceeds $-35.5$. The program can thus use $-35.5-2^{-20}$ for every unlisted energy. For the auxiliary calculation the threshold exceeds $5$. Integer residuals and a positive Taylor expansion with a geometric tail give the following outward bounds.

| Twist index $j$, angle $2\pi j/30$ | Count below the cutoff | Eight-site trace upper bound |
| ---: | ---: | ---: |
| 0 | 9 | 32.8693362622716023 |
| 6 | 9 | 5.2616355362402283 |
| 10 | 13 | 0.6094599468473202 |
| 12 | 13 | 0.2916087027714767 |
| 15 | 11 | 0.1935067786067650 |

The weights $(1,12,20,12,15)/60$ average the character of spin $s$ to the nonnegative integer $1-s+\lfloor s/2\rfloor+\lfloor s/3\rfloor+\lfloor s/5\rfloor$. This bounds the scalar eighth moment by $1.9100011291076657<1.911$. The auxiliary measurements imply

$$
M_0\le2.06297690,\qquad M_1\ge2.09653454,\qquad M_2\le2.13083802 .
$$

For $H=1.0182$ and $y=0.966$ this gives $M_2-(H+y)M_1+HyM_0\le-0.00000051939372$. The spectral theorem on the scalar subspace places an eigenvalue in $(y,H)$. Concentrating the remaining eighth powers on one mode and applying the imaginary-twist estimate with $u=2/75$ gives

$$
F_{224}(8)\le
\frac{H^{224}+(1.911-H^8)^{28}}{1-0.9868^{224}(3+2\cdot0.003/0.997)}
<67.119056810 .
$$

The direct count includes the magnetizations omitted in the shorter reference calculation.

## Finite energy tests

For any trial $\phi$ and $g=2/n$ use

$$
P_n(y)=\langle\phi,(G_n-yI)(G_n-(y+g)I)\phi\rangle .
$$

The fixed-size gap implies $P_n(x_n)\ge0$. If the preceding length gives a density floor $r$, monotonicity gives $x_n\ge nr$. Negative upper bounds at $nr$ and $U>nr$ exclude the whole interval by convexity, so $x_n>U$. This test also excludes a zero trial.

The ten-site comparison acts on all 856,945 zero-magnetization configurations. The Marshall sign and reciprocal binomial gauge make $80I-2h_{10}$ nonnegative with integer entries. A positive integer vector gives a maximum row ratio at most 175.89689193. This proves $E_0(10)/J>-47.950$, since every integer-spin multiplet has a neutral member.

For the ten short rings with bond dimension 111, the checker builds the transfer and contact insertions from all physical words of lengths one through three. It projects the neutral doubled magnetic slice onto 11 spin blocks and restores the magnetic multiplicities. A direct expansion of the second moment includes the repeated bond, the anticommutator of adjacent bonds and each disjoint separation. Initial matrix entries are computed with 180 fractional bits and retained with 96. For centers $A,B$ with Frobenius radii $a,b$, a product of square matrices of order $d$ carries radius $a\Vert B\Vert_F+b\Vert A\Vert_F+ab+d2^{-96}$. Each center product uses five digits per entry in base $2^{24}$. A convolution band has absolute sum below $5\cdot400\cdot2^{48}$.

### Spin-reduced measurements

Let $Y_{ij}^{s,m}$ be the real unit Hilbert–Schmidt tensor in $\mathrm{Hom}(V_j,V_i)$ with positive highest component and the usual lowering convention. The 988-dimensional trial uses the paper's short-ring normalization. The 1573-dimensional trial is defined directly by the rounded gauge-transformed multiplicity matrices,

$$
(A_m)_{ij}=\frac{W_{ij}}{2^{128}}\sqrt{\frac{2i+1}{5}}\ Y_{ij}^{2,m}.
$$

The checker verifies the local bounds on this trial itself. In particular a gauge approximation does not have to preserve a previously claimed energy. A separate construction of the same $W$ checks its exact digest.

Put $D^0_0=I$ and $D^r_q=Y_{22}^{r,q}$ for $r>0$. In the convention $\mathcal L_D(X)=\sum_{a,b}D_{ab} A_a X A_b^\dagger$, a matrix element from spin $s$ to spin $t$ is proportional to $Y_{ts}^{r,q}(m)$. This follows from covariance and multiplicity one for each allowed $r$ in $\mathrm{Hom}(V_s,V_t)$. The program measures the highest-to-highest element $C_{tsr}$ directly and multiplies it by $Y_{ts}^{r,q}(m)/Y_{ts}^{r,t-s}(s)$ for the required magnetic labels. The transpose relative to the paper's convention cancels because reversing the order of every product permutes the list of ordered words.

Every run of $\ell$ occupied bonds at order $k$ uses all words of length $k$ visiting every one of these bonds, divided by $k!$. The site operators in a word are expanded in the $D^r_q$ basis. Multiplying the reduced transitions along paths from spin $s$ back to spin $s$ gives the insertion $Q_{\ell k}$ of Appendix A. At order two, $2Q_{12}$ and $2Q_{22}$ supply the repeated and adjacent terms respectively.

The small angular calculations use $2^{-248}$ grids, and the contractions use $1/U$ with $U=2^{110}$. The program checks 11,976 allowed spin paths including possible cancellations. The reference magnetic amplitude has squared magnitude at least $1/70$. The total coefficient error for a single insertion is below $2^{23}/U$ in operator norm. The per-entry bound for evaluating a reduced map at a center of maximum entry $M$ is $5\cdot10^6(1+M)/U$. It allows 43 inner multiplicities, at most five neighboring spins per leg, rounded angular coefficients of magnitude at most 8 and leg entries of magnitude at most 2. The coefficient-budget program checks these estimates. Propagation of input errors uses $\Vert\mathcal L_D\Vert\le \Vert D\Vert\Vert T\Vert$ and $\Vert T\Vert\le1.011$. For dimension 988 the latter bound is checked on the **uncompressed** blocks first.

The dense certificate uses $D_g=2^{26}$. For a factor rounded to this grid each integer row has squared length at most $4D_g^2$. Absolute partial dot sums obey the same bound. Every residual integer $z$ on the squared grid contributes $\lceil |z|/2^{14}\rceil^2$ to the upper sum, with the rounded magnitude strictly below $2^{24}$. At most 17,000 entries per row keep that sum below $2^{63}$. An integer upper square root of the total, scaled by $2^{-38}$, bounds the Frobenius error.

### Discarded modes and long-ring moments

At dimension 988 the two signs of a symmetrically deflated matrix are compared to $371I/1024$ using separate Gram factors. The discarded compression has norm below $0.364$ after rounding allowances. The polar estimate in Section 4 controls replacement of the proposed columns by an isometry. The retained-retained sum over separations is evaluated by a geometric recurrence. For a retained $\lambda$ with $|\lambda|>0.42$, a mixed term uses the identity

$$
b^{\mathsf T}D^{-1}b=2b^{\mathsf T}v-v^{\mathsf T}Dv+
(b-Dv)^{\mathsf T}D^{-1}(b-Dv),\qquad D=\lambda I-QTQ
$$

on the complement, where $\Vert D^{-1}\Vert\le(0.42-0.364)^{-1}$. Individual upper bounds on the squared norms of the inserted retained columns improve the complementary tails. This stage gives $x_{164}/164>-0.000037$.

At dimension 1573 a positive-map test gives $\Vert T\Vert\le1.011$, $\Vert\Phi_{\lvert Y\rvert}\Vert\le1.041$ and $\Vert\Phi_{Y^2}\Vert\le4.201$ for $Y=h_{\rm bond}+\kappa I$, $\kappa=4.76124819623059$. For a positive physical insertion $O$, an order unit $X>0$ satisfying $\Phi_O^{\ast}\Phi_O(X)\le b^2 X$ suffices. A maximal eigenmatrix of this self-adjoint positive operator may be chosen Hermitian. Iteration on its order bounds between $\pm cX$ gives the result on the entire matrix space. Integer congruences followed by strict diagonal dominance establish the positive inequalities. The two-spin angular projections use all 25 physical eigenvectors. The test includes the error of the rational approximation to the new tensor.

For the ordinary transfer the program bounds the norm of a deflated matrix by comparing its squared Gram matrix plus a proposed positive factor with $2^{-52}\lceil0.844^2 2^{52}\rceil I$. This gives $\Vert QTQ\Vert<0.845$ on all 41 nonempty blocks. The other label is empty. The homotopy, resolvent bounds, multiplicities and interior trace estimate are those of Appendix A. Both response residuals at orders zero through two are measured from the same nominal coefficients. The program evaluates all 51 required scalar pairings for each of the 38 isolated roots, including all degree-four terms. It then computes the exterior series and symmetric interior errors using outward integer intervals with denominator $10^{76}$.

For $X=h_n+n\kappa I$ the raw moments are $\langle\psi,X^j\psi\rangle$. Form the polynomial

$$
(1-\tau z)^2(z+a)(z+a-2/n),\qquad
a=n(K-\kappa)-y,
$$

using $\tau=0$ at 224 sites and $0.0612$ at 312. Combine the coefficients of each moment before choosing its unfavorable endpoint. Omitting either the change of origin or the filter gives a positive outgoing test at 312 with these same intervals. At 2496 only the zeroth and first moments are needed. The norm interval is strictly positive, so their quotient plus $2496(K-\kappa)$ is a valid shifted variational upper bound.

## A second check of the upper sign

The stationary test starts with the raw integer tensor. The auxiliary letter construction uses monomial coordinates. With $G_j=\mathrm{diag}\binom{2j}{b}$, the left and right matrices have angular factors $G_j^{-1}/(2j+1)$ and $G_j$. Each magnetic row of the forward and dual contractions is checked. Direct insertion of $2S^z\otimes S^z+S^+\otimes S^-+S^-\otimes S^+$ avoids using a derivative of the leading transfer root.

For a scale $s>0$ the integer test verifies $L,R,sL-T^{\ast}L,sR-TR>0$ by 884 positive leading minors in 44 matrices. Set $D_R=R-TR/s$, $D_L=L-T^{\ast}L/s$ and $d=\mathrm{Tr}(LD_R)=\mathrm{Tr}(D_LR)>0$. Complete the map by

$$
\Xi_D(X)=\mathcal L_D(X)/s+
\frac{\mathrm{Tr}(D)\mathrm{Tr}(D_LX)}{5d}D_R .
$$

The map from the tensor product is completely positive. Its identity slice fixes $R$ on the right and $L$ on the left. Thus the normalized trace against $L$ of a string of these maps applied to $R$ defines a state on each finite interval. The added term vanishes on all spin components, which are traceless. The common internal-bond expectation obeys $e+K<-10^{-14}$. For each even $m\ge2496$, the sole closing bond costs at most four in exchange units. Monotonicity and the variational principle give

$$
\frac{E_0(2496)}{2496J}\le\frac{E_0(m)}{mJ}\le\frac{(m-1)e+4}{m}.
$$

Taking the limit on the right proves the required finite upper sign independently of the long-ring contour calculation.
