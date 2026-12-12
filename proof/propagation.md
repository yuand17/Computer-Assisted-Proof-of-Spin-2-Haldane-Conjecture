# From the four finite inputs to a uniform gap

The [periodic spectrum](ordering.md), the [spatial spectrum](spatial.md) and four finite estimates suffice. The verification code implements two schedules. We write **PLAIN** for the shorter calculation giving $J/6890$ and **FRESH** for the [sharper calculation](rate.md) giving $J/6200$.

Work in units of $J$. With $K=4.76124821542906$ exact, put $a_n=-E_n-nK$ for the ground energy $E_n$, $F_n(t)=\operatorname{Tr}\exp[-t(H_n+nK)]$ and $R_n(t)=e^{-ta_n}F_n(t)$. The numerical premises are

$$
F_{224}(8)\le67.3,\qquad a_{224}\le0.00132,\qquad
a_{312}\le0.000261,\qquad a_{2496}\ge0.
$$

These use total energy deficits. Both proofs also require a unique ground, $\Delta_n\ge2/n$ and at least three first excited states on every even ring $n\ge4$. At each fixed $t>0$, the common spatial list $F_n(t)=\sum_i r_i(t)^n$ must have nonnegative entries, a simple maximum and at least three copies of the next value. The argument needs only even physical lengths.

## Pressure and the three exhaustive cases

For $t\ge u$, $c=e^{-2(t-u)/n}$ gives $R_n(t)-1\le c(R_n(u)-1)$. Hence for $F_n(u)\le H$ and $a_n\le D$,

$$
F_n(t)\le(1-c)e^{ta_n}+cH e^{(t-u)a_n}
\le e^{tD}[1+c(He^{-uD}-1)].
$$

Both summands in the middle are increasing in the deficit. This avoids imposing the upper deficit on the wrong side of a normalized trace. At $n=224$ take $u=8,t=448$. The normalized spatial probabilities have $39/28$ power sum at most one, so raising the resulting upper bound to $39/28$ bounds $F_{312}(448)$. Both programs verify that this is below $e^{448D}(1+96e^{-896/312})$ for $D=0.000261$. The same damping inequality propagates this envelope.

At a parent $n$ suppose $F_n(t)\le e^{tD}(1+v e^{-2t/n})$ for $t\ge t_0$. Set $D'=2D-d$ and choose $t_0\le\tau\le B$. Spatial squaring yields

$$
F_{2n}(\tau)\le e^{\tau D'}(1+M),\qquad
M=e^{\tau d}(1+v e^{-2\tau/n})^2-1.
$$

If $a_{2n}<D'$, the next envelope starts at $\tau$ with coefficient $V\ge M e^{\tau/n}$. If $a_{2n}\ge D'$, including equality, then $R_{2n}(B)-1\le M e^{(\tau-B)/n}$. Using the child ground alone in the numerator gives the two initial purities

$$
T(n,B)=\frac{F_{2n}(2B)}{F_{2n}(B)^2}\ge(1+M e^{(\tau-B)/n})^{-2},
\qquad
S(n,B)=\frac{F_{2n}(2B)}{F_n(2B)^2}\ge\frac{e^{-2Bd}}{(1+v e^{-4B/n})^2}.
$$

PLAIN uses the weaker $V e^{-B/n}$ in the thermal denominator. FRESH uses the direct bound on $M$ there and the rounded $V$ only to continue. Both spatial bounds use the parent $v$.

| Parent $n$ | $(\tau,B,w_1)$ | PLAIN $(D,d,D')$ | FRESH $(D,d,D')$ |
|---:|---:|---:|---:|
|312|966, 1210, 452|261, 392, 130|261, 392, 130|
|624|1528, 2184, 838|130, 208, 52|130, 210, 50|
|1248|2596, 4114, 1632|52, 104, 0|50, 100, 0|

Energy columns use millionths. Each time floor advances to the preceding $\tau$. The only path past the third row would require $a_{2496}<0$.

## Inversion and two simultaneous changes

Let $P_k=\sum_i b_i^k$ for probabilities $b_i$ with head $x$. Put $P=P_2$. With a fixed tail cap $b_i\le gx$ off the head, $P\le x^2+gx(1-x)$. Multiplicity gives $P\le x^2+(1-x)^2/3$, invertible on the needed branch since $x\ge P>1/4$. In each case let $x_0\le x$ give equality for the actual $P$, and set $u=1/x_0-1$. The multiplicity case uses $g=u/3$.

For the variable taking value $b_i$ with probability $b_i$, collapse the tail to its mean $y(x)=(P-x^2)/(1-x)$. Equality at $x_0$ gives $P\le x_0$. For $t\in[x_0,x]$ one has $y(t)\le t$, so $(1-t)y'(t)=y(t)-2t\le0$. Thus $[y(x),x]$ contains $[gx_0,x_0]$. For a convex function the original expectation dominates the collapsed expectation by Jensen. The collapsed expectation dominates the expectation for the inner law with the same mean by the secant through the outer endpoints. Concavity reverses both inequalities. Applying the powers $2j-1$ and $j-1$ for $1<j\le2$ gives

$$
\frac{P_{2j}}{P^j}\ge C_j=\frac{1+u g^{2j-1}}{(1+ug)^j},
\qquad
\frac{P_{2j}}{P_j^2}\ge A_j=\frac{1+u g^{2j-1}}{(1+u g^{j-1})^2}.
$$

The singleton is immediate and $j=1$ follows by continuity. Both expressions are nonincreasing in $u$ at fixed $g\le1$ by logarithmic differentiation. For $g=u/3$ both reduce to $(1+3z^c)/(1+3z)^c$ with $(z,c)=(g^2,j)$ or $(g^j,2)$, decreasing for $z\le1$. Thus a lower purity $p$ and a tested upper inverse $p(1+u)^2\ge1+gu$ are safe. The multiplicity branch requires $u\le3$ and $p>1/4$. A fixed cap must be rounded up **before** inversion and retained throughout the moment comparison. Each comparison works on its own domain, so the rule for choosing between them needs no optimality proof.

Write $C_j(s)$ and $A_j(s)$ for the bounds from a spatial purity lower $s$, and similarly for the thermal lower $p$. Widening $w$ to $jw$ alone gives $p^j C_j(s)$ and $A_j(s)$. Indeed the spatial list at $(w,2B)$ supplies the numerator factor $P_{2j}/P_2^j$ while $F_{2jw}(B)\le F_{2w}(B)^j$. The first estimate requires only $2jw$ even. Time dilation exchanges the roles. After the width-only change to $w_1$, set $z=B/w_1$. At a later width $w$ and time $zw$ the two paths give

$$
X=p^j C_j(s),\quad Y=s^j C_j(p),\qquad
p'=A_j(X),\quad s'=A_j(Y).
$$

The thermal cap for $Y$ is $e^{-z}$. For $X$ inverted after widening to $W=jw$ the old time is still $zw$, so the cap increases to $e^{-z/j}$. Both codes do this and use exact $j=W/w$ after rounding $W$ to an even integer.

## Directed tests and finite lengths

- [PLAIN code](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/powers2/plain.py), lines 12–82, uses [directed arithmetic](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/directed.py), lines 28–95. For $z=(x-1)/(x+1)\le1/3$ on the reduced interval, the omitted log series is at most $2z^{69}/[69(1-z^2)]\le9z^{69}/276$. Signed powers of two use ordered endpoints. Twice term 21 bounds the exponential remainder at argument at most $1/8$. Squaring, reciprocal reversal and integer square roots preserve enclosure.
- [FRESH code](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/powers2/fresh.py), lines 19–101, imports [root and exp](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/scalar_recheck.py), lines 17–81. For $x^{h/k}$ it tests $\operatorname{upper}(l^k)\le\operatorname{lower}(x^h)$ and $\operatorname{upper}(x^h)\le\operatorname{lower}(b^k)$. Signed shifts implement the ceiling of a positive product divided by a power of two. The exponent compensates exactly. Decimal only proposes endpoints. Integer powers and square roots have direct enclosures. At reduced argument at most one, twice term 29 bounds the exponential remainder. For negative arguments the reciprocal of the positive partial sum is an upper bound.
- The initial factor $67.3e^{-8(0.00132)}-1$ is positive, so upper products are valid. The FRESH test at 312 divides 96 by an upper exponential on the right. All moment numerators round down and denominators up. Both codes retest inverse endpoints and reject disabled assertions.

The [PLAIN transcript](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/quickfinal.log) gives terminal widths $5072,4778,6286$ with both purities at least $P(0.1)$, now writing $P(q)=(1+q^2/3)/(1+q)^2$. Below twice each terminal width $W$, $2/L>1/W$. With terminal time $T_f=BW/w_1$, the largest cost $\max(W,T_f/2.3)$ is $4114\cdot6286\cdot10/(1632\cdot23)<6890$. The standalone script prints this result. The [combined verifier](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/verify.py), lines 132–139, also asserts the cost and checks FRESH.

For FRESH put $C=6200$. The first widths all satisfy $w_1<C$. For each interval $2w\le L\le2W$ with $W<C$, $2/L\ge1/W>1/C$. When $W\ge C$, including equality, $X$ at the right endpoint is a lower bound for the thermal purity throughout. Indeed $p^j$ and $C_j$ are nonincreasing in $j$ at a fixed inverse pair. The strict check $X>P(3/U)$ with $U\ge e^{zw/C}>1$ is conservative since $P$ decreases on $[0,3]$. It forces $x>1/4$ and $P(1/x-1)\ge X>P(3/U)$. Thus $3e^{-zw\Delta_L}\le R_L(zw)-1=1/x-1<3/U$. This proves $\Delta_L>1/C$ on every interval even when $L/2$ is odd.

## Infinite continuation

The [invariant](invariant.md) supports a finite induction for any requested $L$. Given both purities at least $P(q)$, $0<q\le0.1$, take $j=1+\epsilon\le1.001$. Multiplicity gives the intermediate lower $m=(1+3(q/3)^{2j})/(1+q)^{2j}$ and the simultaneous update $q'=3(v/3)^j$, where $P(v)=m$. Since $P(q)\ge m\ge(10/11)^3>P(1/4)$, one has $q\le v<1/4$.

With $r=\log(3/q)$, implicit differentiation gives

$$
\partial_j\log v=\frac{(1+v)(1+v^2/3)}{v(1-v/3)}
\left[\log(1+q)+r\frac{3(q/3)^{2j}}{1+3(q/3)^{2j}}\right]
\le (1+1.42q)(1+q(r/3-0.46))\le1+0.65qr.
$$

The prefactor decreases since its derivative has numerator $-9+6v+6v^2+6v^3-v^4<0$. At $v=q$ its product with $q$ is $1+q(4+q+q^2)/(3-q)$. Use $\log(1+q)\le q-q^2/2+q^3/3$ and $1.42+1.142(r/3-0.46)<0.65r$ for $r\ge3.4$. The elementary bounds $3.4<\log30<3.5$ and monotonicity of $qr$ give $1.001(1+0.65qr)<1.23$.

Thus $r'=\log(3/q')\ge r+2.17\epsilon$, so $q'\le q$ and $(q')^{3/4}\le q^{3/4}(1-1.62\epsilon)$ by $e^{-x}\le1/(1+x)$. For $\Phi(q)=r-1.001-q^{3/4}/2$ this gives

$$
\Phi(q')-j\Phi(q)\ge\epsilon(1.001-j+1.31q^{3/4}-0.65jqr)\ge0
$$

because $r q^{1/4}\le4\cdot3^{1/4}/e<2$. Advancing an even width $w\ge2000$ by two and scaling time proportionally therefore preserves the lower bound on $\Phi(q)/B$. Every subsequent even length is $2w$ or $2w+2$ at some such step. At the current time $B$ the width-only ratio $j=L/(2w)$ gives $B\Delta_L\ge\log(3/v)\ge r-1.23(j-1)>\Phi(q)$. This needs no trace at odd width.

For PLAIN, $\Phi(0.1)>2.31$. For FRESH the strict upper-exponential test at line 90 gives $\Phi(0.001)>7$. Its [transcript](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/fresh.log) records widths $15016,15764,15940$ with terminal times below $40198,41085,40183$, all below $7C$. The [combined run](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/quickfinal.log) agrees. Each tail thus has a common lower bound strictly above its target. Taking the minimum over the finite prefixes and three alternatives preserves a strict margin for the infimum. The [manuscript](../paper/spin2-en.pdf) uses a [shorter argument](tail.md) at the smaller terminal parameter.
