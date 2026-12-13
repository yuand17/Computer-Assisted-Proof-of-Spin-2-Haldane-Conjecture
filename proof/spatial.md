# Spatial ordering, the winding estimate and the limiting spectrum

Use the [same spin-two model and determinant lemma](ordering.md), at a fixed $\beta>0$ and unit coupling. Write $Z_N(\theta)$ for the partition function with a single seam rotation, with $e^{i\theta}$ multiplying the term raising the left spin on the seam and $e^{-i\theta}$ its adjoint. Define $q_w(N)$ as the Fourier coefficient at winding $w$. Let $K$ be the unshifted real history operator defined in Section 3 below and $r_{w,j}$ the singular values on the subspace of winding $w$, in decreasing order with zeros appended. Put $r_w=r_{w,1}$. We obtain for every even $N\ge4$

$$
 q_w(N)=\sum_j r_{w,j}^{N},\qquad
 r_{w,2}\le \sqrt{r_{w-1}r_{w+1}}\le r_w,\qquad
 r_{-w}=r_w,\qquad 0<r_1<r_0.
 \tag{4}
$$

In particular the largest modulus in the full space is simple and the second modulus occurs at least three times. A scalar energy shift $H_N\mapsto H_N+N\kappa I$ multiplies all $r_{w,j}$ at this $\beta$ by the same $e^{-\beta\kappa}$.

## 1. Turning the signed gate

Fix $p\ge1$ and $\delta=\beta/p$. On one bond use $G=e^{-\delta h^{\rm s}}$, the physical exchange heat gate after the sign on either endpoint. With occupations labeled $a,b,a',b'\in\lbrace0,\ldots,4\rbrace$ define the reshaping

$$
 R_{(a',4-a),(4-b',b)}=G_{a'b',ab}.
$$

There are four required properties.

1. Each entry is positive exactly when the row and column have equal occupation sums. This is the original conservation $a'+b'=a+b$ and the strict positivity within each two-site sector proved in [the determinant proof](ordering.md).
2. $R$ is real symmetric positive definite. Let $F|a\rangle=|4-a\rangle$ and $G'=(I\otimes F)G(I\otimes F)$. Since $F$ exchanges the ladders and negates $S^z$, one has $G'=\exp(\delta\sum_\alpha A_\alpha\otimes A_\alpha)$ for the three real matrices $A_\alpha=S^z,S^+/\sqrt2,S^-/\sqrt2$. Thus $R^0_{(a',a),(c',c)}=G'_ {a'c',ac}$ is the sum of outer products of the vectors of entries of all words $A_{\alpha_1}\cdots A_{\alpha_l}$, with positive weights $\delta^l/l!$. These words span every elementary matrix, by diagonal interpolation in $S^z$ and the nonzero ladders. Finally $R=(I\otimes F)R^0(I\otimes F)$.
3. $R$ commutes with $U\otimes DUD$ for all spin-two rotations $U$, using the diagonal sign $D$ of [the determinant proof](ordering.md). In the occupation basis $FD$ is rotation by $\pi$ about $y$ and $FD\ U\ DF=\bar U$, as follows by acting on the four symmetrized strands with the spin-half rotation and conjugation. Hence $G'$ commutes with $U\otimes\bar U$. In index order $(a',c',a,c)$ the four covariance matrices on its entries are $U,\bar U,\bar U,U$. Regrouping the indices into $(a',a),(c',c)$ proves that $R^0$ commutes with $U\otimes\bar U$. Conjugating back gives the asserted symmetry. The equivalent order $DUD\otimes U$ follows by replacing $U$ by $DUD$.
4. The symbol of $VRV^{\mathsf T}$ is stable. In $VGV^{\mathsf T}$ the entries on strand sets $A',B',A,B$ are the physical entries divided by $\sqrt{\binom4{a'}\binom4{b'}\binom4a\binom4b}$, where lower-case letters denote cardinalities. In the reshaped version the output sets are $A',A^c$ and the input sets are $(B')^c,B$. Complementation preserves each binomial weight. With the input complement in the symbol, the four monomials involve exactly the same sets as in the original gate, up to reordering. The symbol is a variable permutation of that of the projected gate. This is why using normalized physical occupation vectors is important here.

## 2. Finite checkerboards

Number $2p$ time layers by $j$ modulo $2p$. In a layer act on bonds $(i,i+1)$ with $i+j$ even. Use the same signed basis throughout. Denote the count at site $i$ just after the layer by $a_{i,j}$. Time is periodic because of the trace. Put $x_{i,j}=a_{i,j}$ for $i+j$ even and $x_{i,j}=4-a_{i,j}$ otherwise. At an active gate, the pair $x_{i,j},x_{i,j-1}$ is the row of $R$ and $x_{i+1,j},x_{i+1,j-1}$ is its column. At the seam the factor is $e^{i\theta(a'-a)}$, by conjugating that gate on its left spin. This equals $e^{i\theta(x_{i,j}+x_{i,j-1}-4)}$. The seam pairs cover all time coordinates once. Their exponents sum to the single charge $M=\sum_j (x_j-2)$ on the chain of $2p$ time sites.

Let $A$ be the product on disjoint pairs $(j,j-1)$ for even $j$ and $B$ that for odd $j$, using $R$ in both. They commute with the alternating spin action and $M$. They need not commute with each other. For $N=2m$ the exact trace at depth $p$ is

$$
 Z_{2m,p}(\theta)=\mathrm{Tr}[(AB)^m e^{i\theta M}]
 =\mathrm{Tr}[T_p^m e^{i\theta M}],\qquad
 T_p=A^{1/2}BA^{1/2}.
$$

This uses $AB=A^{1/2}T_p A^{-1/2}$, with the similarity preserving charge. The positive definite $T_p$ has positive eigenvalues $\lambda_{p,w,j}$ in charge $w$. Consequently $q_{p,w}(2m)=\sum_j\lambda_{p,w,j}^m$. Each block of $AB$ is primitive. Every elementary nearest-site move is permitted in a period since the other gates can stay diagonal, and all diagonals are positive. The fixed-charge configurations are connected by these moves. It follows that for any unit top eigenvector $\chi_w$ of $T_p$ in charge $w$, the vector $A^{1/2}\chi_w$ can be chosen strictly positive and the block top is simple.

Apply the determinant proof to $T=T_p$ with $W=VA^{1/2}$, $k=4p+w$. Then

$$
 WT_p^rW^{\mathsf T}=V(AB)^r A V^{\mathsf T}.
$$

The right side has stable symbol by composition, using $V^{\mathsf T}V=I$. Its entries are nonnegative. The left side is positive definite on the physical strand subspace and provides the Gram expansion. No stability or entrywise property of the square root has been assumed. Equations (2)–(3) in [the determinant proof](ordering.md) and the coefficient argument there give, for interior sectors with a second state,

$$
 \lambda_{p,w,2}\le
 \sqrt{\lambda_{p,w-1,1}\lambda_{p,w+1,1}}
 \le\lambda_{p,w,1}.
 \tag{5}
$$

At the two extreme charges we pad the absent eigenvalues with zeros. Each fixed winding is eventually interior as the depth grows.

Spin symmetry gives a central weight in every multiplet, and the two trial overlaps from [the determinant proof](ordering.md) apply to the positive eigenvectors of $AB$. Thus $T_p$ has a unique global top, a singlet, and the largest charge-one eigenvalue is carried by a triplet. In view of (5), it is the second full eigenvalue and occurs at least three times. This statement alone is enough for power comparisons at fixed even lengths. Indeed the normalized spatial list at length $2m$ is proportional to $\lambda_{p,w,j}^m$. All inequalities between its finite sums of powers at the required even lengths pass to the limit whenever the functions of those sums are continuous there. A strict admissibility threshold at the limit holds at all sufficiently large $p$. The next two sections identify the actual limiting eigenvalue lists as well.

## 3. The history representation

Spin-two time reversal squares to one. Choose an orthonormal basis fixed by it, so $G_a=iS^a$ is real skew-symmetric, $\Vert G_a\Vert=2$, and $-h=\sum_a G_a\otimes G_a$ on one bond. On the disjoint union of ordered simplices $0<t_1<\cdots<t_k<\beta$ with labels from three colors, use Lebesgue measure on each time simplex, counting on labels and unit mass for the empty history. On its complex $L^2$ space let $K(x,y)$ be the trace of the product of the $G_a$ in the merged increasing time order, ignoring the null set of collisions. Exchanging histories leaves that order intact. The kernel is real symmetric and bounded in absolute value by $5\cdot 2^{|x|+|y|}$. Hence

$$
 \Vert K\Vert_{\rm HS}^2\le25e^{24\beta}.
$$

The tensor powers of a common three-dimensional rotation acting on the color indices define a unitary representation $\mathcal U_g$ commuting with $K$, by simultaneous conjugation inside the trace. For the axial seam choose the rotation giving the indicated exchange phases. Then

$$
 Z_N(\theta)=\mathrm{Tr}(K^N\mathcal U_\theta).
$$

For detail, expand the physical exponential in ordered events with one of $N$ bonds and three colors at each event. The total absolute bound is $5^N e^{12N\beta}$ for the physical trace expansion, since each rotated generator also has norm two. Group by separate bond histories. Their interleavings partition the global ordered simplex up to null sets. Each site gives the trace on its two incident histories and on the seam the color indices on one end are transformed by the corresponding rotation matrix. Contracting them is precisely the last factor $K\mathcal U_\theta$ of the cycle, with the cycle orientation chosen to place the rotated factor at the prescribed endpoint. Reversing the convention replaces $\theta$ by $-\theta$ and has no effect by spin reversal. For a general rotation the color sums are tensor contractions, so the same calculation works beyond signed permutations. One may truncate the number of events on each history, apply the Hilbert–Schmidt trace identity to $K^{N-1}$ and $K\mathcal U_\theta$, and pass to the limit by Hilbert–Schmidt convergence and the absolute expansion bound.

The compact self-adjoint kernel decomposes on each nonzero eigenspace into finite-dimensional integer-spin multiplets. By axial Fourier projection, $q_w(2m)=\sum_j r_{w,j}^{2m}$. The sign of a spatial eigenvalue itself has no bearing on these even powers. A rotational scalar contributes once at charge zero only, and every nonscalar contributes once at each of charges zero and one. Thus $q_0-q_1$ is the scalar moment and $Z_N(0)-(q_0-q_1)=3q_1+2\sum_{w\ge2}q_w$, where the common argument $N$ is understood.

## 4. Passing the order to the limit

For fixed $N=2m\ge4$ the finite physical checkerboard converges in norm to the physical heat kernel uniformly in real seam angle, by the fixed-size product estimate in [the determinant proof](ordering.md). Unitary conjugation bounds the seam generators uniformly. Fourier extraction gives, for each fixed $w$ and every integer $m\ge2$,

$$
 \lim_{p\to\infty}\sum_j\lambda_{p,w,j}^{m}
 =\sum_j (r_{w,j}^2)^m .
$$

For fixed $w$ the squared sums on the left are bounded by a constant $C$ by taking $m=2$. Append zeros and extract a coordinatewise convergent subsequence of each ordered list by diagonal compactness. For $m>2$ its power tail beyond index $l$ is at most $C(C/l)^{(m-2)/2}$ uniformly, since the term at index $(l+1)$ is at most $\sqrt{C/l}$. The limit list therefore has the stated powers for every integer $m\ge3$. Such powers identify each coordinate. Take $m$-th roots as $m\to\infty$ to recover the largest value, subtract one copy of its powers and repeat. The root limit follows by bounding the $m$-sum above by the cube sum times the maximum to power $m-3$ and below by the maximum to power $m$. This includes multiplicities and zero tails. Every subsequence has the same possible coordinate limit, so $\lambda_{p,w,j}\to r_{w,j}^2$. Passing (5) to this limit proves the order in (4).

## 5. Separating the top

For $u>0$, the complex seam $\theta=-iNu$ can be spread to equal factors $e^{\pm u}$ on all bonds by a diagonal similarity $\exp(\sum_i a_i S_i^z)$, changing a forward exponent by $a_i-a_{i+1}$. The coefficients $q_w$ are nonnegative and the Laurent series converges absolutely on every circle of positive finite radius, by matrix exponential expansion in $e^{\pm i\theta}$. For a finite matrix $X$ one has $|\mathrm{Tr} e^X|\le\mathrm{Tr}\exp[(X+X^{\ast})/2]$. In a unitary triangularization the real parts of the eigenvalues are the diagonal entries of the Hermitian part, so this follows by the triangle inequality and Jensen's inequality on its spectral resolution.

Here the Hermitian part of the distributed Hamiltonian differs from the original by $(\cosh u-1)$ times the total transverse exchange. A single transverse bond has norm $\sqrt{22}$. In charge zero its tridiagonal off-diagonals are $2,3,3,2$, giving eigenvalues $0,\pm2,\pm\sqrt{22}$. At absolute charges $1,2,3,4$ the sums of squares on the superdiagonal are $21,12,4,0$ respectively from the ladder formula. Each bounds the squared norm as the eigenvalues occur in opposite pairs. Eigenvalue monotonicity now gives

$$
 q_w(N)\le Z_N(0)\exp\left(N\ [\beta\sqrt{22}(\cosh u-1)-u|w|]\right).
 \tag{6}
$$

For fixed $\beta$ choose $u>0$ small enough to make the bracket negative at $|w|=1$. The even $N$-th roots of $q_w(N)$ and $Z_N(0)$ tend to $r_w$ and $r_0$ respectively. This follows from the power sums and the inclusion of a central weight in every multiplet. Then $r_1<r_0$. Also $q_1(N)>0$ by the path with a single occupation transported once around the ring, in a signed magnetic basis where adding a scalar to the negative Hamiltonian makes every Laurent coefficient entrywise nonnegative. Therefore $r_1>0$. Equation (4) excludes a second neutral mode above $r_1$ and a second top at $r_0$. Every charged mode appears also at charge one up to spin reversal. At modulus $r_1$ there is a nontrivial spin multiplet and hence at least three copies. All statements are pointwise in $\beta$. They require no exchange of the low-temperature and large-volume limits.

## 6. Background

* Borcea and Brändén, [arXiv:0809.0401v3](https://arxiv.org/pdf/0809.0401v3), physical p. 4, algebraic symbol and Theorem 1.1(b). The multi-affine case gives exactly the input complement used here.
* Chen and Liu, [arXiv:2610.06724v2](https://arxiv.org/pdf/2610.06724v2), physical pp. 50–51, Corollary C.16 and its proof. Their quadratic signature computation includes the local signed heat gate on the boundary of the triangle inequalities. The present spectral order requires the additional determinant argument.
* OpenAI, [The periodic spin-one Haldane gap, 24 September 2026](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026/paper.pdf), Proposition 3.1, (3.1)–(3.8), physical pp. 6–8. The site dimension here is five. The tensor action on colors allows all rotations.
