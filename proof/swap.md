# Uniqueness by averaging exchanges of two copies

Use $J=1$ and $h_i=\mathbf S_i\cdot\mathbf S_{i+1}$, $\delta A=\sum_i[h_i,A]$ on local observables of the full spin-two algebra on $\mathbb Z$. The sign convention for ground states is $\theta(A^{\ast}\delta A)\ge0$. We use the periodic proof including concentration on **both** axes.

## Checks on varying supports

See the [growing-interval argument](bulk.md) for details. The separated-insertion idea has a spin-one precedent in [Tasaki v2, physical pp. 19–23, Lemma 5.3 and Proposition 5.4](https://arxiv.org/pdf/2610.34330v2). The restriction to translation invariance in that paper is explicit on physical p. 42. No stronger conclusion is being imported.

At terminal width $w_{\ast}$ the [tail estimate](tail.md) works for every even $w\ge w_{\ast}$ with time $B=z w$ and the same $z$ throughout a given branch. Both relative tails are at most $q_w\le 3e^{-1.1}e^{-6.9w/w_{\ast}}$. This supplies the exponential input used below without any infinite-volume spectral assumption.

* At $\beta=2zw$ the spatial tail in trace norm at even length $l\ge w$ is bounded by $q_w^{l/w}$. At length $2w$, squaring the thermal weights gives $R_{2w}(\beta)-1\le q_w^2$. Width-only interpolation and then squaring give $R_N(\beta)-1\le9q_w^2$ at every even $2w\le N\le3w$. The order of limits in the proof is fixed temperature before taking the spatial limit.
* For $p(\beta)=\log\Vert K_\beta\Vert$ and limiting ground density $e_\infty$, $0\le p(\beta)+\beta e_\infty\le\log5$. In $2p(\beta)-p(2\beta)$ use the upper log trace at length $2w$ for the first term and the lower log trace, subtracting $\log(1+q_{2w})$, for the second. The physical ground factors cancel. With $\eta=\exp(-6.9w/w_{\ast})$ the difference is between zero and $5\eta^2/w$. Summing the dyadic differences with weights $2^{-i-1}$ gives $p(\beta)+\beta e_\infty\le10\eta^2/(3w)$.
* The block kernel $B_A$ has $B_A^{\ast}=B_{\mathcal R\bar A\mathcal R^{\ast}}$ by the real word basis and reflection $\mathcal R$ in space. The conjugated observable is essential. Reversing spatial order does not reverse time within a word. Thus $\Vert B_A\Vert_{\rm HS}^2\le \Vert A\Vert^2 Z_{2m}(\beta)$ for a block of length $m$. For $m\ge w$ even, division by the dominant modulus to power $m$ leaves a norm at most $\sqrt{1+q_w^2}\Vert A\Vert$, with no factor exponential in the support.
* Replacing the interior of a long interval by an open minimizer costs at most 24 in the two cut terms. Adding an artificial closing bond and comparing minima costs at most 12 more. This identifies the density of every translation-invariant ground with $e_\infty$. For a self-adjoint contraction on $w\le m\le2w$ even, use cells $s=m+4w$ separated by two powers of length $2w$. For fixed $w,\beta,m$ send the repetition count to infinity first. Golden–Thompson and the two trace-norm replacements bound the centered log moment by $e t^2/2+52\eta^2$ for $|t|\le1$. Applying $t=\pm\eta$ gives the uniform error $54\eta$. The finite repetition trace uses a Hilbert–Schmidt norm twice and an operator norm on the remaining factors. Positivity of the actual physical trace suffices even for a nonnormal block.

These bounds establish uniqueness among translation-invariant ground states and trace-norm convergence for periodic reductions on intervals up to half the ring. The growing-block comparison uses the **same** periodic ring of length $2w+2$ for the complementary lengths $w$ and $w+2$. By Schmidt equality and trace-norm contraction of the ordered eigenvalue list, the even spectra differ in $\ell^1$ by at most $140\eta$. Thus they have a probability limit, and the swap expectations $p_{2w}=\mathrm{Tr}(\rho_{2w}^2)$ approach a positive limit $p$.

## GNS statement

At every fixed local support the commutators eventually stabilize, and the centered periodic variational inequality passes to

$$
 \omega(A^{\ast}\delta A)\ge\frac1{6200}
 \left(\omega(A^{\ast}A)-|\omega(A)|^2\right).
$$

The support of a $k$-fold commutator grows by at most two sites per step and the norm of a bond commutator is at most 12. For support length $m$ the bound $12^k\prod_{j=0}^{k-1}(m+2j+1)\Vert A\Vert$ guarantees analytic local vectors in a common time neighborhood. Symmetry follows from stationarity applied to $B^{\ast}A$, and the null-space identification uses the same relation against all local vectors. This establishes the positive self-adjoint ground generator, a simple zero eigenvector and gap at least $J/6200$ after restoring units. In [the second infinite-chain note](uniqueness.md), the two spectral measures in the commutant argument have opposite Fourier support. Their equality implies support at zero, so cyclicity and the one-dimensional kernel force the commutant to be scalar. This establishes purity of the periodic limit without assuming the competing state is normal in this representation.

## Independent shortcut for unrestricted uniqueness

Here we give the version of the two-copy argument used in Section 8 of the [paper](../paper/spin2-en.pdf). It uses convergence of the even purities. An [alternative argument](uniqueness.md) uses a weak limit.

In $\rho=\omega\otimes\omega$ with cyclic vector $\xi$, let $S_j$ exchange the copies on $[1,2j]$, $Y_n=n^{-1}\sum_{j=1}^n S_j$. The $S_j$ commute. Since $\rho(S_iS_j)=p_{2|i-j|}$ with $p_0=1$, the inner products of $Y_n\xi,Y_m\xi$ tend to $p$ as both lengths increase. This follows by discarding any fixed diagonal band before taking the limit. Thus $Y_n\xi$ is Cauchy. On a fixed local observable $D$, $S_jD=\sigma(D)S_j$ eventually, with $\sigma$ the half-line exchange. The uniform norm bound therefore gives a strong self-adjoint limit $V$ with $VD=\sigma(D)V$. The product of the two pure representations is irreducible, so $V^2=pI$. In particular, for $A_n=Y_n/\sqrt p$ we have $\Vert(A_n^2-I)\xi\Vert\to0$ and $\Vert A_n\Vert\le p^{-1/2}$.

Let $H_j$ denote the sum of the two copy bonds, $d_j$ its change upon swapping just one endpoint, and $\partial$ the doubled commutator. Then $\Vert d_j\Vert\le24$. The identity $[H_0,A_n]=-d_0 A_n$ is exact. At bond $2j$ only $S_j$ contributes. All other summands in $A_n$ commute with both $H_{2j}$ and $S_j$. As $d_{2j}S_j$ is skew-adjoint,

$$
 \mathrm{Re}\big[A_n(\partial A_n+d_0 A_n)\big]
 = \frac1{p n^2}\sum_{j=1}^n d_{2j},
 \qquad \Vert\mathrm{Re}[\cdots]\Vert\le\frac{24}{pn}.
$$

Now fix an arbitrary ground state $\theta$. Its left and right translation averages converge locally to $\omega$ by translation-invariant uniqueness. For fixed $n$ choose arbitrarily distant cuts $l,r$ on opposite sides of a central observable $X$ such that the translates $A_l,A_r$ of $A_n$ have small squared errors $(A_j^2-I)^2$ in $\theta\otimes\omega$. This is possible by the preceding reference estimate and the two one-sided averages. Send $n$ to infinity after making this choice at each $n$. Put $W=S_{[l+1,r]}A_l A_r$. The two neighborhoods are disjoint, so $W^{\ast}W=A_l^2A_r^2$ approaches the identity on the product vector. The displayed operator estimate bounds the real part of the energy of $W$ by $48/(p^2 n)$, by multiplying each single-cut bound by the norm of the opposite squared correction. The Gram argument in [the uniqueness proof](uniqueness.md), (6), forces the second copy of the resulting vector into its ground space up to a vanishing norm error. Yet $W^{\ast}(I\otimes X)W=(X\otimes I)W^{\ast}W$. Taking expectations yields $\omega(X)=\theta(X)$. This proves unrestricted uniqueness. The right correction may sit outside the exchanged interval because the same $d_r$ results from swapping either endpoint.
