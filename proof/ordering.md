# A determinant proof of the spectral ordering on both axes

Consider the zero-field nearest-neighbor ring of even length $N\ge4$, one spin two at every site, no other interactions, and the normalization

$$
H_N=\sum_{i=0}^{N-1}\mathbf S_i\cdot\mathbf S_{i+1},\qquad
\mathbf S_N=\mathbf S_0,\qquad \mathbf S_i^2=6I .
$$

Write $M=\sum_i S_i^z$, $E_w$ for the bottom in $M=w$, and $E_{w,2}$ for the next eigenvalue there, counting multiplicity. The ground is a unique singlet. The full first gap $\Delta_N$ and the first further singlet gap $g_N$ obey

$$
 E_{w,2}\ \ge\ (E_{w-1}+E_{w+1})/2,\qquad
 g_N\ \ge\ \Delta_N=E_1-E_0\ \ge\ 2/N .
 \tag{1}
$$

Here the first formula is for interior charges, and the subscript $1$ on $E_1$ denotes charge one. Its minimizer belongs to a triplet. For each fixed inverse temperature $\beta>0$, the spatial history kernel has a simple top modulus and at least three equal copies at the second modulus. In particular for either axis a normalized power list has every tail probability bounded by one third of its total tail. Multiplying the Hamiltonian by $J>0$ multiplies (1) in energy units by $J$ and replaces $\beta$ by $\beta J$. The bound $2/N$ itself vanishes at large length.

The central step uses a two-row Gram determinant. Its upper estimate comes from four variables in a stable polynomial. Its lower estimate keeps just one square in a Cauchy–Binet expansion. Both estimates work with a fixed invertible change of columns, an important detail on the spatial axis.

## 1. Symbols and the two-row bound

On $L$ labeled binary strands use basis vectors indexed by occupied sets $S\subseteq [L]$. For a matrix $D$ preserving cardinality set

$$
 P_D(x,y)=\sum_{S,T}D_{S,T}x^S y^{T^c},\qquad
 x^S=\prod_{i\in S}x_i .
$$

Complementation in the second argument implements composition. Indeed the coefficient of $\prod_i z_i$ in $P_D(x,z)P_F(z,y)$ is $P_{DF}(x,y)$. Symbols on disjoint tensor factors multiply.

A polynomial is stable if it never vanishes when every argument has positive imaginary part. Products, variable identifications and permutations preserve stability. So do real specialization, coefficient extraction in a single variable, and coefficientwise limits at bounded degree, allowing a zero result. For the limit assertion, through a putative interior zero of a nonzero limit take a complex line on which the limit does not vanish identically. On a small circle about the zero, the argument principle contradicts convergence from zero-free polynomials. This gives real specialization by approaching from above. The leading coefficient in any variable is stable by sending that variable to $iR$ and dividing by $(iR)^d$ for its degree $d$. Thus the degree does not drop with the other arguments in the upper half-plane. At positive degree the logarithmic derivative in that variable has strictly negative imaginary part there, by summing the reciprocals of differences from the roots. Differentiation and evaluation at zero now give the coefficient assertion. In particular stable symbols compose whenever the resulting symbol is nonzero.

A nonzero real quadratic $q(z)=z^{\mathsf T}Bz/2$ with symmetric $B$ and nonnegative coefficients is stable exactly when $B$ has one positive eigenvalue, counting multiplicity. Indeed for $s>0$ coordinatewise we have $q(s)>0$. A zero at $a+i s$ would require $a^{\mathsf T}Bs=0$ and $q(a)=q(s)$. The orthogonal hyperplane in this form has no positive direction when there is only one. With at least two positive directions it has one, which can be rescaled to give a zero.

Suppose $D$ is a real symmetric entrywise nonnegative positive semidefinite matrix with stable symbol. For two $k$-sets $S=I+i$ and $S'=I+j$ differing by a single exchange, put $U=I+i+j$ (the plus sign adds a strand). Extract the coefficient of $x^I y^{U^c}$ in the variables other than $x_i,x_j,y_i,y_j$. Write $d_S=D_{S,S}$ and $c=D_{S,S'}$. The resulting quadratic is

$$
 d_U x_i x_j+d_I y_i y_j+d_S x_i y_j+d_{S'}x_jy_i+
 c(x_i y_i+x_j y_j).
$$

Its Hessian has nonpositive determinant by the preceding signature test, also when the quadratic is zero. Setting $a=d_U d_I$, $b=d_S d_{S'}$, $e=c^2$, direct expansion gives determinant $(a-b-e)^2-4be$. This yields $|\sqrt b-\sqrt e|\le\sqrt a$. Positive semidefiniteness gives $b\ge e$, so

$$
 0\le \det D[\lbrace S,S'\rbrace,\lbrace S,S'\rbrace]
 = b-e\le 2\sqrt{ab}.
 \tag{2}
$$

**Spectral consequence.** Let $T$ be real symmetric positive definite on a finite physical space graded by occupation $k$. Let $W$ be a fixed injective real map from that space to the strand space, preserving occupation. Suppose $D_r=WT^r W^{\mathsf T}$ is entrywise nonnegative with stable symbol for all positive integers $r$. In the $k$ block assume a unit top eigenvector $\chi_1$ has $u_1=W\chi_1$ strictly positive on **all** $k$-sets. Write $\lambda_k$ for the top eigenvalue in that block, $\lambda_{k,2}$ for its second eigenvalue. For an orthonormal eigenbasis there, put $u_j=W\chi_j$. A second column $u_2$ is independent of $u_1$. Since the exchange graph of $k$-sets is connected, $u_2(S)/u_1(S)$ differs on some adjacent pair $S,S'$. For that fixed pair the Gram determinant in (2) for $D_r$ is a sum over $i<j$ of nonnegative terms

$$
 (\lambda_{k,i}\lambda_{k,j})^r
 \left(u_i(S)u_j(S')-u_i(S')u_j(S)\right)^2 .
$$

The coefficient for $i=1,j=2$ is strictly positive. Each diagonal entry at size $l$ is at most $\Vert W\Vert^2\lambda_l^r$. In (2) the four sizes are $k,k,k-1,k+1$. Taking $r$-th roots and canceling $\lambda_k$ gives

$$
 \boxed{\lambda_{k,2}\le\sqrt{\lambda_{k-1}\lambda_{k+1}}}.
 \tag{3}
$$

This compares actual eigenvalues of $T$ with multiplicities, even if $W$ is not isometric or its image is a proper subspace. No assertion of stability for $W$ alone is needed.

There is also log-concavity of the block tops when the positivity hypothesis holds in every block. Set all $x_i=z$ and $y_i=1$ in the symbol. Its coefficients are the sums of matrix entries at each occupation. The polynomial has only real nonpositive roots by stability and nonnegativity. Its coefficients are log-concave. In fact multiplication by $1+t z$ for $t\ge0$ preserves log-concavity with interval support by expanding the adjacent minors and using the decreasing consecutive ratios. Factoring into such terms and possible powers of $z$ proves the assertion. The $r$-th root of each coefficient tends to $\lambda_k$ because the sum is $\sum_j\lambda_{k,j}^r(\sum_S u_j(S))^2$ and the top overlap is positive. Thus $\lambda_{k-1}\lambda_{k+1}\le\lambda_k^2$.

## 2. Physical heat kernels

The isometry $V$ from a spin-two site to four strands sends occupation $a=0,\ldots,4$ to the normalized sum of words with $a$ ones. In this basis $S^z=a-2$ and the raising coefficient is $\sqrt{(4-a)(a+1)}$. They agree with the sums over the four spin-half strands. Use $V$ also for the tensor product of these isometries. Apply the diagonal sign $D|a\rangle=(-1)^a|a\rangle$ on one sublattice, corresponding to a minus sign per occupied strand there. The notation $H^{\rm s}$ means the conjugate by this unitary. The spin action is conjugated too.

A spin-half exchange after signing is $I/4-K/2$, where $K$ is the outer product of $|10\rangle+|01\rangle$ with itself. The sixteen strand exchanges across a bond sum to its physical interaction on the symmetric space. The full strand Hamiltonian commutes with every on-site permutation. For $s\ge0$, $e^{sK}=I+cK$ with $c=(e^{2s}-1)/2$. Its symbol on the pair is

$$
 (x+u)(y+v)+c(x+y)(u+v).
$$

The Hessian eigenvalues are $2+2c,-2c,-2,0$ by the four orthogonal sign vectors. The on-site averaging projection $(I+\mathrm{Swap})/2$ on two strands has symbol $[(x+u)(y+v)+(x+v)(y+u)]/2$ and Hessian eigenvalues $2,0,-1,-1$. Both symbols are stable. The product of averaging projections on adjacent pairs, cycled repeatedly, converges to the full symmetric projection. On the orthogonal complement of the common fixed subspace, one pass has norm strictly below one by compactness, since preserving a norm would require equality at every projection. The full strand exponential is a limit of products of the pair gates with the harmless positive scalar factors. At fixed size and time a pass of step $1/p$ has error $O(p^{-2})$ by Taylor expansion and the total error is $O(p^{-1})$ by telescoping. Projection on both ends and the symbol rules now give a stable, entrywise nonnegative symbol for $V e^{-tH^{\rm s}}V^{\mathsf T}$ at every $t>0$. The same proof applies to a single bond.

The heat kernel is strictly positive in each allowed physical charge sector. Unit transfers along nearest-neighbor edges connect occupations at fixed sum with capacity four, as can also be seen by projecting exchanges on the connected strand graph. The negative Hamiltonian after a scalar shift is entrywise nonnegative and its exponential includes every finite path with positive weight. By Perron–Frobenius the top in each block is simple and strictly positive. This property is inherited by its image under $V$ at every allowed strand word. In (3) take $T=e^{-H^{\rm s}}$, $W=V$, $k=2N+w$. Taking logarithms proves the first inequality of (1).

To identify spin, pair sites across the two sublattices. On each pair take four oriented strand singlets and project to the two symmetric spaces. In the signed basis all coefficients can be chosen nonnegative and the projection is nonzero. This gives a singlet product with positive overlap with the Perron eigenvector at charge zero. In its charge sector the latter has definite spin by simplicity, so it too has spin zero. Every integer-spin multiplet has a zero weight, giving a unique global ground. Replacing one strand singlet in the construction by $|11\rangle$ gives in the same way a nonzero spin-one trial of charge one. Thus the charge-one minimizer belongs to a triplet. Every positive-spin multiplet contains a charge-one vector. Spin reversal gives $E_{-1}=E_1$. By (3) at charge zero no further singlet can lie lower than this triplet. The first excited level therefore has multiplicity at least three, without requiring a strict comparison with the first excited singlet.

## 3. The finite magnetic energy bound

Here we give a ground-energy proof, independent of the finite-temperature Fourier argument. Perturb the exchange by real bond fields

$$
 H(b)=H_N+\sum_i\left[-b_i(S_i^z+S_{i+1}^z)+b_i^2/2\right].
$$

Its bottom has a global minimum over the fields by continuity and coercivity. Choose a minimizer of smallest support size. If a field is nonzero, cut there and at the opposite bond. Identify the reflected half with the first half by spatial reflection and spin time reversal. A vector in these bases has coefficient matrix $C$ of Hilbert–Schmidt norm one. Right multiplication is transposed when an operator acts on the second tensor factor. As time reversal sends each spin to its negative, the action of $S_l^\alpha+S_{\sigma(l)}^\alpha$ on a cut becomes $LC-CL$ with $L=S_l^\alpha$ Hermitian. For a cut bond, adding $6I$ to its energy gives one half the sum of squared Hilbert–Schmidt norms of $LC-CL-bC$, with $b=b_i$ on the $z$ component and zero otherwise.

Put $P=(CC^{\ast})^{1/2}$, $Q=(C^{\ast}C)^{1/2}$. Then

$$
 \Vert LC-CL-bC\Vert_{\rm HS}^2
 \ge \tfrac12\big(\Vert LP-PL\Vert_{\rm HS}^2+\Vert LQ-QL\Vert_{\rm HS}^2\big).
$$

In a singular value decomposition $C=U\mathrm{diag}(s_i)V_0^{\ast}$ put $A=U^{\ast}LU$, $B=V_0^{\ast}LV_0$. Each pair $i<j$ contributes excess $2s_i s_j|A_{ij}-B_{ij}|^2$. The diagonal contribution is nonnegative. The left and right internal energies on $C$ agree in sum with the average of the two reflected trials with matrices $P,Q$. To see this, the two marginal matrices are $CC^{\ast}$ and $(C^{\ast}C)^{\mathsf T}$. The $P$ trial copies the left half to the right, reversing the internal fields under time reversal. The $Q$ trial copies the right half to the left with the same reversal. The copy has the same internal expectation as the retained half because its marginal is the transposed matrix in the reflected basis. Both crossing fields are set to zero. The cut estimate therefore bounds the average of the trial energies by the original ground energy at the minimizing fields.

Each trial must attain the global minimum. The two numbers of nonzero fields average to the number of nonzero internal fields, strictly less than the original support size. This contradicts minimality. Consequently $H(b)\ge E_0 I$ for every $b$. In sector $M=w$ take all $b_i=2w/N$ to obtain $E_w\ge E_0+2w^2/N$. This finishes (1). In particular the magnetic argument alone would leave the energy of a further singlet unspecified.

The spatial version and source checks are in [the spatial transfer argument](spatial.md).
