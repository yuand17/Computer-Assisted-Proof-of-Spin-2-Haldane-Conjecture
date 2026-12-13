# Infinite chain II. A ground state without assumed translation invariance

Use the [fixed nearest-neighbor spin-two interaction and local ground-state convention](bulk.md). Assume the uniform periodic first gap $c>0$ in units of $J=1$ and the conclusions of [Part I](bulk.md). Then the ground state $\omega$ there is pure, has a unique ground vector and gap at least $c$ in its Gelfand–Naimark–Segal (GNS) representation, and is the **only** algebraic ground state on the full infinite chain. The last claim concerns every competing ground state, including any that might fail to be translation invariant or pure. In original units the gap conclusion is at least $cJ$.

Here are the exact ingredients for the uniqueness step after translation-invariant uniqueness has been proved.

1. The distinguished state $\omega$ is pure, translation and reflection invariant, with the local gap inequality (1) below.
2. There is a sequence of intervals $[1,n]$, $n\to\infty$, for which $\mathrm{Tr}[(\rho_n^\omega)^2]$ stays bounded away from zero. The entropy comparison in Part I supplies this along even lengths.
3. Every translation-invariant algebraic ground state equals $\omega$.

In particular no rate of convergence for a competing state at either end of the line is assumed. The argument uses two independent copies of the spin system. An exchange of the copies on a long finite interval commutes with the total energy except at the two boundary bonds. The main step is to construct local corrections at these two cuts that make the excitation energy vanish in the limit. The proof uses weak operator limits only in the reference representation. The operators tested in a competing state are always local.

## 1. Local inequality, GNS gap and purity

For local $A$, embed its support with the periodic seam far outside. At finite size apply the gap to the centered trial vector $(A-\omega_N(A))\Omega_N$. Passing to the periodic limit gives

$$
 \omega(A^{\ast}\delta A)\ge c\big(\omega(A^{\ast}A)-|\omega(A)|^2\big),
 \qquad \omega(\delta A)=0 .
 \tag{1}
$$

All commutators have stabilized on the fixed support by the time the limit is taken. The inequality is non-strict even when all finite inequalities were strict.

Here are details identifying this form with the spectral statement. In the GNS triple $(\pi,\mathcal H,\Omega)$ define $D\pi(A)\Omega=\pi(\delta A)\Omega$ on the dense local vectors. Since $\delta(A^{\ast})=-(\delta A)^{\ast}$ and $\omega(\delta(B^{\ast}A))=0$, this definition is symmetric in the two local vectors and independent of the representative of a null vector. For support contained in an interval of $m$ sites,

$$
 \Vert\delta^k A\Vert\le12^k\prod_{j=0}^{k-1}(m+2j+1)\Vert A\Vert.
 \tag{2}
$$

Indeed the support can grow by at most one site on each side per commutator, and one bond gives a commutator norm at most $12\Vert A\Vert$. Thus the series for $\exp(itD)$ converges on every local vector for $|t|<1/24$. It preserves norms there by expanding the squared norm, grouping the absolutely convergent products by degree and using symmetry to cancel all positive degrees. If $D^{\ast}\xi=\pm i\xi$, pairing with the series would multiply the functional $\langle\xi,\cdot\rangle$ on the local vectors by $e^{\pm t}$. Isometry and density exclude such a nonzero $\xi$, choosing the sign of $t$ appropriately. Thus $D\pm i$ have dense ranges. The closure has closed ranges there by $\Vert(D\pm i)\psi\Vert^2=\Vert D\psi\Vert^2+\Vert\psi\Vert^2$, hence is self-adjoint. In detail, for an adjoint-domain vector solve the corresponding shifted equation with the closure and subtract. The difference lies in the zero deficiency kernel. Write $G=\overline D$. By graph closure, (1) gives $G\ge c(I-|\Omega\rangle\langle\Omega|)$ and $G\Omega=0$.

For small $t$ the same series (2) for a local operator converges in norm and is the limit of finite-chain Heisenberg evolutions, since the fixed-degree commutators eventually agree and the bounds are uniform. By density this convergence extends to the full algebra. Products and inverses pass to the limit using isometry. Composition gives automorphisms $\alpha_t$ for all real times. The spectral theorem and (2) identify $e^{itG}\pi(A)\Omega=\pi(\alpha_t A)\Omega$ first at small $t$, then for all $t$. For example the integral Taylor remainder on a local vector is bounded by $|t|^k\Vert G^k\pi(A)\Omega\Vert/k!$. This also gives covariance on the cyclic domain and hence on $\mathcal H$.

If $C$ is in the commutant of $\pi$, then

$$
 \langle \pi(A)\Omega,e^{itG}C\Omega\rangle
 =\langle\Omega,C e^{-itG}\pi(A)^{\ast}\Omega\rangle .
$$

This follows by moving $\pi(A)^{\ast}$ through $e^{itG}$ and then commuting $\pi(\alpha_{-t}(A^{\ast}))$ with $C$. The two finite complex spectral measures representing this same function have support respectively in $[0,\infty)$ and $(-\infty,0]$. Uniqueness of Fourier transforms forces support at zero. For instance one can integrate against the Fourier transforms of smooth compactly supported test functions to identify the measures. By density $C\Omega\in\ker G=\mathbb C\Omega$, and cyclicity makes $C$ scalar. Thus the representation is irreducible and $\omega$ pure. Explicitly a positive functional dominated by a multiple of $\omega$ defines a bounded positive form on local GNS vectors by evaluating $A^{\ast}B$. Its representing operator commutes with $\pi$ by multiplication on the two arguments. It must be scalar, excluding a nontrivial convex decomposition.

## 2. Exchanging two copies at a single boundary

Use the doubled algebra with interaction $h_j=h_j^{(1)}+h_j^{(2)}$ on sites $j,j+1$ and write $\partial=\delta_1+\delta_2$ for its local commutator. Let $s_j$ be the unitary exchanging the two spins at site $j$ between copies, and $S_{[a,b]}=\prod_{a\le j\le b}s_j$. Each is a self-adjoint involution. Define the local change

$$
 d_j=s_{j+1}h_j s_{j+1}-h_j=s_j h_j s_j-h_j .
$$

The equality follows from symmetry of $h_j$ under exchanging both endpoints. For $S=S_{[l+1,r]}$ only two bonds change, so

$$
 \partial S=S(d_l+d_r)=-(d_l+d_r)S .
 \tag{3}
$$

Work first in the product representation of $\rho=\omega\otimes\omega$, with cyclic vector $\xi=\Omega\otimes\Omega$. It is irreducible. Indeed, taking matrix elements in one tensor factor of a bounded operator commuting with both local algebras gives scalar operators in the other factor by Section 1. Thus the original operator is identity on that factor tensored with an operator commuting with the second representation, and hence scalar. We suppress representation symbols below.

For $S_n=S_{[1,n]}$, the finite-dimensional swap identity gives

$$
 \rho(S_n)=\mathrm{Tr}[(\rho_n^\omega)^2]\ge b>0
$$

along the specified sequence. The last assertion follows from $-\log\sum p_i^2\le-\sum p_i\log p_i$ by Jensen on its eigenvalues and bounded interval entropy. By separability and boundedness select a common subsequence with weak operator limits $S_n\to V$ and $d_n S_n\to T$. This can be done by diagonal extraction on a countable dense set of vectors, since all operator norms are uniformly bounded. In particular $V=V^{\ast}$ and $\langle\xi,V\xi\rangle\ge b$.

Denote by $\sigma$ the automorphism swapping the two copies on all sites $j\ge1$. For any local $A$, eventually $S_n A=\sigma(A)S_n$ and $d_n$ commutes with $\sigma(A)$. Passing to weak limits gives

$$
 VA=\sigma(A)V,\qquad TA=\sigma(A)T .
$$

Since $\sigma^2=1$, both $V^2$ and $VT$ commute with every local operator. By irreducibility, $V^2=\gamma^2 I$ with $\gamma>0$, so $V=\gamma U$ for a self-adjoint unitary $U$, and $T$ is a scalar multiple of $V$.

In fact $T=0$. Stationarity gives $\rho(\partial S_n)=0$. Reflection $j\mapsto n+1-j$ leaves the product state and $S_n$ fixed and exchanges $d_0$ with $d_n$. Thus by (3) the two summands in $\rho((d_0+d_n)S_n)$ are equal and sum to zero. In particular $\langle\xi,T\xi\rangle=0$ while $\langle\xi,V\xi\rangle>0$, proving the assertion.

## 3. Producing bounded local corrections

For each $\epsilon>0$ there is a finite self-adjoint local operator $A$ on the doubled chain, supported in $[1,m]$ for some finite $m$, with $\Vert A\Vert\le M=1/\gamma$ and

$$
 \Vert(A^2-I)\xi\Vert<\epsilon,\qquad
 \Vert(\partial A+d_0 A)\xi\Vert<\epsilon .
 \tag{4}
$$

To see this, use the three vectors together in the direct sum of three copies of the product Hilbert space. Along the subsequence,

$$
 \gamma^{-1}(S_n\xi,\ S_n U\xi,\ d_nS_n\xi)
 \ \rightharpoonup\ (U\xi,\ \xi,\ 0).
$$

The weak limit lies in the norm closure of the convex hull of the terms. Otherwise the separating hyperplane from the closest point of that closed convex set would contradict weak convergence. Take a finite convex combination of $S_n/\gamma$ with these three errors all below $\epsilon/(M+2)$, and call it $A$. Its norm bound holds already in the local algebra. Equation (3) gives the second inequality of (4). The first follows from $\Vert A^2\xi-\xi\Vert\le M\Vert A\xi-U\xi\Vert+\Vert AU\xi-\xi\Vert$. No product of two weakly converging sequences was used. The approximation includes the cost of the boundary commutator, not just a norm approximation on $\xi$.

## 4. An arbitrary competing ground state

Let $\theta$ be any algebraic ground state. The translates of $\theta$ are ground states, and averages of translates remain ground states. Any local limit of the Cesàro averages of translates in either one-sided direction is translation invariant by telescoping and is still a ground state. By uniqueness in Part I every such limit is $\omega$. Diagonal compactness therefore gives convergence of the whole averages on each fixed local observable.

Work now with the product state $\theta\otimes\omega$ and its GNS vector $\chi=\Omega_\theta\otimes\Omega$. For a fixed $A$ from (4) use the positive local observable

$$
 B=(A^2-I)^{\ast}(A^2-I)+(\partial A+d_0 A)^{\ast}(\partial A+d_0 A).
$$

The translated expectations of $B$ in $\theta\otimes\omega$ have one-sided Cesàro limits $\rho(B)<2\epsilon^2$, because the second state is translation invariant. Hence there are arbitrarily distant left and right positions with expectation below $2\epsilon^2$ each. Fix any central local test observable $X$. Choose positions $l<0<r$ so far away that the two translates of the support including its neighboring bonds are disjoint and avoid $X$, with $X$ supported strictly inside $[l+1,r]$. For $A_j=\tau_j A$ we then have for $j=l,r$

$$
 \Vert(A_j^2-I)\chi\Vert<2\epsilon,\qquad
 \Vert(\partial A_j+d_j A_j)\chi\Vert<2\epsilon .
$$

It is immaterial whether the lengths needed to locate these positions diverge rapidly as $\epsilon\to0$.

Use the local operator $W=S_{[l+1,r]}A_l A_r$. Its norm is at most $M^2$. Equation (3) and the product rule give

$$
 \partial W=S_{[l+1,r]}
 \big[(\partial A_l+d_lA_l)A_r+A_l(\partial A_r+d_rA_r)\big],
 \qquad W^{\ast}W=A_l^2 A_r^2 .
$$

By the disjoint boundary supports, each error can act on $\chi$ first. Thus

$$
 \Vert(\partial W)\chi\Vert\le4M\epsilon,\qquad
 \Vert(W^{\ast}W-I)\chi\Vert\le2(1+M^2)\epsilon .
 \tag{5}
$$

For any local operator $W$ on the two copies, let $P_2=I\otimes|\Omega\rangle\langle\Omega|$. The ground property of the first copy and (1) on the second give

$$
 c\Vert(I-P_2)W\chi\Vert^2
 \le(\theta\otimes\omega)(W^{\ast}\partial W).
 \tag{6}
$$

Indeed expand $W=\sum_i B_i\otimes C_i$. The first-copy term is nonnegative since the matrix $\theta(B_i^{\ast}\delta B_j)$ is positive semidefinite by testing arbitrary linear combinations, and it is paired entrywise with the positive semidefinite Gram matrix $\omega(C_i^{\ast}C_j)$. The sum of the entrywise products is nonnegative by taking the trace of the first matrix times the transpose of the second. Apply the same argument to the difference in (1) in the second-copy term, obtaining exactly (6). This reasoning assumes no GNS gap or purity of $\theta$.

By (5) the right side of (6) is at most $4M^3\epsilon$ and $\Vert W\chi\Vert^2\to1$. Thus $W\chi$ approaches the subspace of vectors $\eta\otimes\Omega$ in norm. Its expectation of $I\otimes X$ tends to $\omega(X)$, since the norm of the projected vector tends to one. On the other hand the exact swap and the disjoint support of both boundary operators give

$$
 W^{\ast}(I\otimes X)W=(X\otimes I) W^{\ast}W .
$$

Its expectation tends to $\theta(X)$ by (5). Consequently $\theta(X)=\omega(X)$ for every local $X$. This proves uniqueness among all algebraic ground states.

## 5. Scope and consequences

The proof uses a second copy only to compare states of the original model. It assumes neither global comparison of the competing representation to the reference one nor a boundary-field spectral gap. Every sequence of finite-chain ground states with local Hamiltonians eventually agreeing with the same interaction in each fixed bulk neighborhood now converges locally to $\omega$. Indeed each subsequential limit satisfies the local ground inequalities, so it must equal $\omega$. This includes free open ends of either parity when both ends recede. It is a statement about local limits and asserts no uniform open-chain gap.

For context, [Tasaki, arXiv:2610.34330v2](https://arxiv.org/pdf/2610.34330v2), Theorem 2.1 on physical pp. 6–7 and the discussion on p. 42, distinguishes uniqueness among translation-invariant states from full uniqueness. That spin-one statement is not used as a spin-two premise. [Matsui, arXiv:1109.5778v1](https://arxiv.org/pdf/1109.5778v1), physical p. 5, Definitions 1.2–1.3 and Corollary 1.6, relates a local gap to the split property. Here the needed nonvanishing swap expectation follows directly from the interval entropy argument of Part I. No split theorem, independent area-law theorem or unstated implementability assumption enters the proof.
