# Infinite chain I. Concentration, local convergence and interval entropy

**Separate implication from the periodic certificate.** Consider the zero-field nearest-neighbor spin-two isotropic antiferromagnet with one site at each point of $\mathbb Z$. Work in units $J=1$. Use the even periodic Hamiltonians $H_N$ with bond norm six. For a local observable $A$ put

$$
 \delta A=\sum_{i\in\mathbb Z}[\mathbf S_i\cdot\mathbf S_{i+1},A].
$$

The sum is finite. An algebraic ground state is a state $\theta$ on the norm closure of the local matrix algebras with $\theta(A^{\ast}\delta A)\ge0$ for every local $A$. Translation invariance here means invariance by a one-site shift.

**Hypotheses.** Assume a unique periodic ground state and a full periodic gap $\Delta_N\ge c>0$ for sufficiently large even $N$, the [spatial history representation](spatial.md), and [concentration in both directions](invariant.md). The [sharper computation](rate.md) gives $c=1/6200$ and an even terminal width $w_{\ast}\le15940$ under the finite verifications. We use the weaker threshold $q\le0.1$ here.

**Conclusions.** There is exactly one translation-invariant algebraic ground state $\omega$. On intervals of up to half the ring, periodic ground-state reductions converge to those of $\omega$ exponentially in trace norm. The entropies of all interval restrictions of $\omega$ are bounded by a common finite constant. Part II, [uniqueness on the infinite chain](uniqueness.md), proves purity and a gap in the ground-state representation and then treats ground states without any assumed translation invariance. The periodic proof uses none of these conclusions.

The translation-invariant argument follows the repeated-insertion strategy of [Tasaki, arXiv:2610.34330v2](https://arxiv.org/pdf/2610.34330v2), especially physical pp. 19–23, Lemmas 5.1–5.3 and Proposition 5.4. Here the inserted operator has a Hilbert–Schmidt bound from reflecting a whole block. It is uniform even for the growing supports used in Section 5.

## 1. Temperatures at every large even width

Use unshifted partition functions $Z_N(t)=\mathrm{Tr}\ e^{-tH_N}$. Both purities are unchanged on removing the common energy shift. Let $B_{\ast}$ be the terminal time and $\zeta=B_{\ast}/w_{\ast}$. For every even $w\ge w_{\ast}$ take $B=\zeta w$ and $\beta=2B$. With $a=2.3/w_{\ast}$, $\eta_w=e^{-aw}$ the incremental argument gives a common inverse parameter $q=q_w$ satisfying

$$
 0<q\le .1,\qquad q\le 2\eta_w .
 \tag{1}
$$

Indeed its $r_i=\log(3/q_i)>2.3w/w_{\ast}+1$ when $w=w_{\ast}+2i$. At the corner the thermal list at $(2w,B)$ and spatial list at $(w,2B)$ both have total tail relative to the largest entry at most $q$, by the inverse bound at purity $P(q)=(1+q^2/3)/(1+q)^2$. The value of $\zeta$ stays fixed at all these widths. In particular the width $2w$ uses temperature parameter $2\beta$ in place of $\beta$.

Let $K_\beta$ be the unshifted real symmetric history operator, $\lambda(\beta)=\Vert K_\beta\Vert$, $C=K_\beta/\lambda(\beta)$ and $P$ the rank-one projection for its largest modulus. All exponents of $C$ used for head replacement below are even. Thus the possible sign of the largest eigenvalue is harmless. For even $l\ge w$,

$$
 \Vert C^l-P\Vert_1=\sum_{\text{tail}}(|\lambda_i|/\lambda)^l
 \le q^{l/w},\qquad
 1\le Z_l(\beta)/\lambda^l\le1+q^{l/w}.
 \tag{2}
$$

Here $\Vert\cdot\Vert_1$ denotes trace norm. For the thermal direction write $R_N(t)=Z_N(t)e^{tE_N}$. We have $R_{2w}(B)\le1+q$, and therefore $R_{2w}(\beta)\le1+q^2$. We will also use all even $2w\le N\le3w$. The width-only crossing in the [power sum inequalities](propagation.md) at $j=N/(2w)$ uses the ordinary moment lemma and is valid up to $j=3/2$. It gives the thermal purity at $(N,B)$ at least

$$
 \frac{1+3(q/3)^{2j}}{(1+q)^{2j}}\ge (1+q)^{-3}>\frac23 .
$$

This step uses only the crossing formula, without the derivative estimate for small $j$. As the maximum probability dominates the purity one already has $R_N(B)\le(1+q)^3$. To keep a convenient constant use instead $Q(p)=(1-p)/(p+\sqrt{(4p-1)/3})$. For $p>2/3$, $Q(p)\le3(1-p)/4$. Thus $R_N(B)-1\le 9q/4<3q$. Squaring the relative tail gives

$$
 R_N(\beta)-1\le9q^2\qquad(2w\le N\le3w,\ N\text{ even}).
 \tag{3}
$$

Neither (2) nor (3) uses an odd physical ring.

## 2. The free energy correction

The ground energy density $E_N/N$ is nondecreasing on even rings by spatial power norms followed by the zero-temperature limit. It is bounded and has a limit $e_\infty$. For $p(t)=\log\lambda(t)$ the thermodynamic identity $p(t)=\lim_{N\to\infty,\ 2\mid N}N^{-1}\log Z_N(t)$ follows from the spatial power sums. Keeping one ground weight and bounding all $5^N$ weights by it gives $0\le p(t)+te_\infty\le\log5$. Also $2p(t)-p(2t)\ge0$ by the temporal power sum.

At our selected $\beta$, (2) at width $w$ gives $2w p(\beta)\le\log Z_{2w}(\beta)$. At width $2w$ it gives $2w p(2\beta)\ge\log Z_{2w}(2\beta)-\log(1+q_{2w})$. Hence

$$
 0\le 2p(\beta)-p(2\beta)
 \le\frac{2\log R_{2w}(\beta)-\log R_{2w}(2\beta)+\log(1+q_{2w})}{2w}
 \le\frac{5\eta_w^2}{w}.
$$

To obtain the last bound use $R_{2w}(2\beta)\ge1$, $R_{2w}(\beta)\le1+q_w^2$ and (1). Apply this at $2^i w$ and telescope using $0\le p(t)+te_\infty\le\log5$. The result is

$$
 0\le p(\beta)+\beta e_\infty
 =\sum_{i=0}^\infty 2^{-i-1}\big[2p(2^i\beta)-p(2^{i+1}\beta)\big]
 \le\frac{10\eta_w^2}{3w}.
 \tag{4}
$$

In particular multiplying by a length of order $w$ still leaves an exponentially small term.

## 3. Reflecting a block with a local insertion

Take any even $m$ with $w\le m\le2w$. For an operator $A$ on these $m$ sites denote by $B_A$ the transfer block with $A$ inserted on this interval. In the real basis of [the spatial construction](spatial.md), Section 3, write $W(x,y)$ for the one-site ordered product of the matrices $iS^\alpha$ from the two histories, before tracing it. It is real and $W(x,y)=W(y,x)$. With $z_0=x,z_m=y$ set

$$
 B_A(x,y)=
 \int\mathrm{Tr}\left[A\bigotimes_{j=1}^m W(z_{j-1},z_j)\right]
 \ d\mu(z_1)\cdots d\mu(z_{m-1}).
$$

In particular $B_I=K_\beta^m$. For fixed $\beta,m$ absolute integrability and square integrability in the two external histories follow from $\Vert W(x,y)\Vert\le 2^{|x|+|y|}$ and the factorial volumes. Interleaving bond events as before proves the exact trace identity with one or any finite number of disjoint blocks. Between them one uses unmodified factors of $K_\beta$. The identity applies to arbitrary, possibly complex, block operators. All site words retain the same time order.

Let $\mathcal R$ reverse the $m$ sites. The adjoint kernel is $B_A^{\ast}(x,y)=\overline{B_A(y,x)}=B_{\mathcal R\bar A\mathcal R^{\ast}}(x,y)$, since reversal of the internal histories interchanges the incident legs of each word but never reverses that word. Consequently the **whole insertion** has the bound

$$
 \begin{aligned}
 \Vert B_A\Vert_{\rm HS}^2
 &=\mathrm{Tr}(B_A B_A^{\ast})\\
 &=\mathrm{Tr}\left[e^{-\beta H_{2m}}
       (A\otimes\mathcal R\bar A\mathcal R^{\ast})\right]
 \le \Vert A\Vert^2 Z_{2m}(\beta).
 \end{aligned}
 \tag{5}
$$

The last step uses the absolute trace bound for a positive matrix paired with any bounded operator. Write $D_A=B_A/\lambda^m$. By (2) $\Vert D_A\Vert_{\rm HS}\le\sqrt{1+q^2}\Vert A\Vert$. This estimate is independent of the number of sites in the chosen range. The boundary histories are traced by the product identity for two Hilbert–Schmidt operators.

Define $\nu_\beta(A)=\mathrm{Tr}(P D_A)$. It is the limit at fixed $\beta,m$ of the periodic Gibbs expectations on larger even rings, by (2) applied to the remaining even length. Hence it is a positive normalized functional and consistent under padding a block with identity factors. For every even $N$ with $N-m\ge w$, the same comparison gives

$$
 \left|\frac{\mathrm{Tr}(e^{-\beta H_N}A)}{Z_N(\beta)}
               -\nu_\beta(A)\right|
 \le (2q+q^2)\Vert A\Vert.
 \tag{6}
$$

Indeed the normalized numerator is $\mathrm{Tr}(D_A C^{N-m})$. Replacing $C^{N-m}$ by $P$ costs at most $2q\Vert A\Vert$. Dividing by $Z_N(\beta)/\lambda^N\ge1$ and accounting for its excess costs at most $q^2\Vert A\Vert$.

## 4. Uniqueness with translation invariance

Translation-invariant ground states exist by taking a subsequential limit of the even periodic ground expectations on all local matrix algebras. Use diagonal compactness and place the seam far from each fixed support. Translation invariance and the ground-state inequalities pass to the limit.

For any translation-invariant algebraic ground state $\theta$, the expected bond energy is $e_\infty$. To check this, replace the interior of an $N$-site interval by a normalized open-chain minimizer $\psi$ using $A_i=|\psi\rangle\langle i|$ for an orthonormal basis of the interval. The map $\sum_i A_i^{\ast}\ \cdot\ A_i$ is unital and positive and leaves exterior observables fixed. Summing the local ground inequalities for the $A_i$ gives

$$
 E_N^{\rm open}\le\theta(H_N^{\rm open})\le E_N^{\rm open}+24 .
$$

Only two boundary bonds of norm six can contribute the error, each before and after replacement. The open and periodic minima differ by at most six. Dividing by $N$ along even lengths gives the claim. In particular $\theta(H_N)/N\to e_\infty$ for the periodic Hamiltonian placed on an interval, even though its closing interaction is artificial in the infinite chain.

Fix $A=A^{\ast}$ with $\Vert A\Vert\le1$ on the above $m$ sites and $|t|\le1$. Put $s=m+4w$ and $A^{(r)}=\sum_{j=0}^{r-1}\tau_{js}A$, where $\tau$ denotes translation. The summands act on disjoint intervals. Let

$$
 M=C^{2w}D_{e^{tA}}C^{2w} .
$$

Using (2) and (5) in the two outside powers gives

$$
 \Vert M-\nu_\beta(e^{tA})P\Vert
 \le 2 q^2\sqrt{1+q^2}\ \exp(|t|)<8q^2
$$

by replacing one factor at a time. The multiple-insertion identity gives $\mathrm{Tr}(e^{t A^{(r)}}e^{-\beta H_{rs}})=\lambda^{rs}\mathrm{Tr}(M^r)$. There is a buffer of $4w$ sites between any two successive insertions, including the final and first ones. For $r\ge2$, $|\mathrm{Tr}\ M^r|\le\Vert M\Vert^{r-2}\Vert M\Vert_{\rm HS}^2$ by trace Hölder. This estimate needs no normality of $M$.

Scalar Jensen on the spectral measure in the state $\theta$, positivity of the trace and the Golden–Thompson inequality give

$$
 \exp\left(tr\theta(A)-\beta\theta(H_{rs})\right)
 \le\mathrm{Tr}\exp(tA^{(r)}-\beta H_{rs})
 \le\mathrm{Tr}(e^{t A^{(r)}}e^{-\beta H_{rs}}).
$$

For completeness the latter inequality follows in finite dimension by applying $|\mathrm{Tr}(XY)^{2k}|\le\mathrm{Tr}(X^2Y^2)^k$ to positive definite $X,Y$ repeatedly. In a unitary triangularization of $XY$ the squared diagonal entries in modulus are at most the diagonal entries of $(XY)^{\ast}XY$ by column norms. Jensen at the integer power $k$ proves the bound, since $\mathrm{Tr}(Y X^2Y)^k=\mathrm{Tr}(X^2Y^2)^k$. Use $X=e^{t A^{(r)}/2^l}$, $Y=e^{-\beta H_{rs}/2^l}$ and the finite-dimensional product formula as $l\to\infty$.

Taking logarithms, dividing by $r$ and sending $r\to\infty$ at fixed $w,m,\beta$ yields

$$
 t\theta(A)
 \le s[p(\beta)+\beta e_\infty]+\log\big(\nu_\beta(e^{tA})+8q^2\big)
 \le t\nu_\beta(A)+\frac{\exp(1)}2t^2+52\eta_w^2 .
$$

Indeed $s\le6w$ makes (4) cost at most $20\eta_w^2$, the $8q^2$ term costs at most $32\eta_w^2$, and use $\log x\le x-1$ and the Taylor remainder for the exponential at $|t|\le1$. Taking $t=\pm\eta_w$ gives

$$
 |\theta(A)-\nu_\beta(A)|\le54\eta_w.
 \tag{7}
$$

Every fixed local self-adjoint observable can be padded to width $w$. As $w$ tends to infinity this comparison forces all translation-invariant ground states to agree, without an assumed temperature limit. Call the common state $\omega$. Its translates, spatial reflections and common spin rotations leave it fixed, also by the finite-ring construction.

## 5. Periodic convergence and the entropy bound

Combine (3), (6), (7). For every even $w\ge w_{\ast}$ and even $w\le m\le 2w$, $m+w\le N\le3w$ even, the reduced density matrices on $m$ consecutive sites obey

$$
 \Vert\rho^{\rm per,0}_{N,m}-\rho^\omega_m\Vert_1
 \le 70 e^{-aw}.
 \tag{8}
$$

In fact (3) bounds the trace distance in the full norm to the ground projector by $2(R_N(\beta)-1)/R_N(\beta)\le18q^2$. The supremum on self-adjoint operators of norm at most one on the block gives precisely (8) using $2q+19q^2\le4q\le8\eta_w$. For any even $N$ large enough take $w=2\lfloor N/4\rfloor$ and $m=N-w$, so every interval up to $N/2$ is included, with padding if necessary. This gives exponential convergence in $N$.

Let $S(m)$ be the entropy of $\rho^\omega_m$ with natural logarithms. The important case of (8) for the next argument is the **same** ring of length $N=m+w$. For its two complementary intervals of lengths $m$ and $w$ the periodic ground entropies are equal by the Schmidt decomposition. Both reduced states satisfy (8), using the same $w$ and the corresponding insertion length. Thus for even $w\le m\le2w$ sufficiently large,

$$
 |S(m)-S(w)|\le C_0(1+w)e^{-aw}
 \tag{9}
$$

for a constant independent of $m,w$. Here is a direct continuity estimate. For two states of dimension $D$ at trace norm distance $2\epsilon\le1$, measure the first in an eigenbasis of the second. The diagonal entropy can only increase by concavity applied to the squared moduli of the change-of-basis entries. The two resulting distributions have total variation at most $\epsilon$ by the trace norm bound. Coupling their equal masses first gives mismatch probability at most $\epsilon$. Conditioning on that mismatch indicator shows their entropy difference is at most $h(\epsilon)+\epsilon\log D$ in magnitude, where $h$ is the binary entropy. Apply the comparison again interchanging the states. With $D\le5^{2w}$ and $h(\epsilon)\le\epsilon(1-\log\epsilon)$ this proves (9).

In particular $S(2^j w_{\ast})$ is bounded uniformly in $j$ by a summable series. More generally from any large even $m$ take $w=2\lceil m/4\rceil$ in (9) and repeat down to a fixed finite range. The successive $w$ are distinct decreasing integers and the errors are bounded by the sum over all large integers. This gives a common bound on all even lengths. For an odd length $m$, $S(m)\le S(m+1)+\log5$ follows by purifying the $(m+1)$-site density matrix and applying ordinary subadditivity to its purifying system and the last spin. Subadditivity itself follows by dephasing in eigenbases of the two marginals and using classical subadditivity. This proves the stated interval entropy bound, with no area-law theorem as a premise.

## Source use

See [Tasaki, v2](https://arxiv.org/pdf/2610.34330v2), physical pp. 6–8 for the statement and scope, pp. 12–13 for the fixed-temperature limit, pp. 17–18 for (4.23)–(4.30) and pp. 19–23 for (5.4)–(5.24). The repeated-insertion strategy and the energy-density argument above are adaptations of that paper. Its spin-one inputs, perturbations, and endpoint fields are not invoked. Here (5) replaces the insertion growth estimate and (8) compares growing blocks on both sides of the same bipartition. The proof of (9) and the [second part](uniqueness.md) use these spin-two bounds.
