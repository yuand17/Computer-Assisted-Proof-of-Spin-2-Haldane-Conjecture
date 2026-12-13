# A single invariant for the entire length tail

This is the continuation used in the [Lean tail argument](../lean/Haldane/Potential.lean). It applies up to $q=0.1$, while the [shorter proof](tail.md) in the paper starts at $q=0.001$. Both use the [thermal and spatial power sums](propagation.md). After one largest weight is removed, the largest remaining weight occurs at least three times in each direction.

For $P(q)=(1+q^2/3)/(1+q)^2$ take $Q$ to be its inverse on $0\le q\le3$. Suppose at a width $w\ge2000$ even and inverse temperature $B>0$ one has

$$
 \min\left\lbrace
 \frac{F_{2w}(2B)}{F_{2w}(B)^2},\quad
 \frac{F_{2w}(2B)}{F_w(2B)^2}
 \right\rbrace\ge P(q),\qquad 0<q\le1/10.
$$

Define

$$
 \Phi(q)=\log(3/q)-1.001-\frac12 q^{3/4}.
$$

Then on every even $L\ge2w$, in units $J=1$,

$$
 \boxed{\quad \Delta_L>\Phi(q)/B>2.31/B . \quad}
$$

For $J>0$ measure times relative to the Hamiltonian divided by $J$ and scale the result by $J$. The lengths $4\le L<2w$ can use the fixed-size bound or [finite interpolation](rate.md).

## 1. The cost of one small crossing

Let $1\le j\le J_{\ast}=1.001$. Write

$$
 r=\log(3/q),\qquad
 m(j)=\frac{1+3(q/3)^{2j}}{(1+q)^{2j}},\qquad v(j)=Q(m(j)).
$$

By the ordinary form of [the moment lemma](propagation.md), increasing the width alone gives a thermal purity lower $m(j)$ at $(2jw,B)$ whenever $2jw$ is even. If $jw$ is even, increasing both width and time by this factor gives a common upper $q'=3(v(j)/3)^j$ for the two new inverse parameters. In particular, only the first claim is used if $jw$ is odd.

Here $q\le v(j)<1/4$ since $m$ decreases, $m(1)=P(q)$, and $(10/11)^3>P(1/4)$. Differentiating $P(v)=m$ gives

$$
 \partial_j\log v
 =\frac{(1+v)(1+v^2/3)}{v(1-v/3)}
  \left[\log(1+q)+r\frac{3(q/3)^{2j}}{1+3(q/3)^{2j}}\right].
$$

The prefactor decreases on this interval. Its derivative has numerator $-9+6v+6v^2+6v^3-v^4$ over $(3v-v^2)^2$. At $q\le.1$ use

$$
 \frac{(1+q)(1+q^2/3)}{1-q/3}\le 1+1.42q,\qquad
 \log(1+q)\le q-.46q^2 .
$$

The logarithm inequality follows for example by keeping the first three alternating terms. Hence

$$
 \partial_j\log v
 \le (1+1.42q)(1+q(r/3-.46))
 \le 1+.65 q r = K(q).
$$

Indeed $1.42+1.142(r/3-.46)<.65r$ for $r\ge3.4$. We use $3.4<\log 30<3.5$, which follows by bounding the exponential series at $3.4$ through degree ten with its geometric remainder, and at $3.5$ through degree six from below. Since $q r\le.35$, this gives $J_{\ast}K(q)<1.23$.

## 2. A local inequality that telescopes

Set $\epsilon=j-1$. Writing $r'=\log(3/q')$ and integrating the derivative bound yields

$$
 r'=j(r-\log(v(j)/q))\ge jr-j K(q)\epsilon
 \ge r+2.17\epsilon .
$$

Thus $q'\le q$ and

$$
 (q')^{3/4}\le q^{3/4}e^{-1.6275\epsilon}\le q^{3/4}(1-1.62\epsilon)
$$

by $1-e^{-x}\ge x/(1+x)$ and $\epsilon\le.001$. It follows that

$$
 \Phi(q')-j\Phi(q)\ge
 \epsilon\left[J_{\ast}-j+1.31q^{3/4}-.65j q r\right]\ge0.
$$

For the last inequality $q^{1/4}r=3^{1/4}r e^{-r/4}\le4\cdot3^{1/4}/e<2$ by maximizing at $r=4$. Therefore the **same** ratio $\Phi(q)/B$ is a lower bound at every later step with $w\mapsto w+2$, $B\mapsto jB$.

For any even $L\ge2w$ take one of these widths $W$ with $L=2W$ or $2W+2$. At its time $T$ and parameter $u$ use just the width crossing $j=L/(2W)$. The new relative tail is at most $v(j)$ computed with $u$. Since the largest excited weight occurs at least three times,

$$
 T\Delta_L\ge\log(3/v(j))\ge\log(3/u)-1.23(j-1)>\Phi(u).
$$

This proves $\Delta_L>\Phi(q)/B$. Finally $.1^{3/4}<.178$ gives $\Phi(q)>3.4-1.001-.089=2.31$. The proof never needs a physical trace at an odd half-length.
