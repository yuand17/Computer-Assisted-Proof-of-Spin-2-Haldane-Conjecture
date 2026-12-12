# Why the bound covers all larger even rings

Here we give the arithmetic and the tail estimate used in Section 7 of the [manuscript](../paper/spin2-en.pdf). The [alternative invariant](invariant.md) also works at larger values of $q$.

## Finite part without the original power evaluators

Use the four [physical inequalities and branch construction](propagation.md), the three rational starts of the sharper schedule and the prescribed width rounding. The program [independent_rate.py](../verification/research/integer-spin/2026-12-12_yuand17_357536b6/independent_rate.py) uses only the Python standard library. It imports no part of the proof or previous numerical results. The physical data are hypotheses of this part.

All model inversions are upper solutions. The script bisects on an integer grid with scale $B=10^{22}$, checks the final inequality after clearing denominators, and uses that same ratio cap for both expressions. For $\exp(t)$ first reduce $|t|$ by halving to $a\le1$. The positive series through degree 27 has remainder at most twice the next term, namely $a^{27}a/(27!\cdot14)$. Taking the reciprocal of the lower sum suffices on the negative side. Square back with upward rounding.

For $0<x<1$, write the exponent as an integer plus $0<b<1$ and handle the integer part exactly. Five outward integer square roots enclose $x^{1/32}=1-h$, with $0\le h\le1/2$ checked. The binomial expansion gives

$$
 (1-h)^b=1-\sum_{i\ge1}u_i,\qquad u_1=bh,\qquad
 u_{i+1}=u_i\frac{(i-b)h}{i+1}.
$$

All terms are positive, with successive ratio below $1/2$. The omitted sum after term 64 is bounded by one more copy of term 64. Subtraction reverses the endpoints. Five outward squarings restore the fractional power. For $x>1$ invert the argument and reverse the bounds when taking reciprocals. This avoids both logarithms in the power evaluator and decimal proposals.

The [recorded output](../verification/research/integer-spin/2026-12-12_yuand17_357536b6/logs/rate.log) gives the following exact terminal times and downward rounded slack in every prefix test requiring more than the $2/L$ estimate.

| Initial parent | Steps after first widening | Terminal width | Terminal time | Prefix tests | Minimum purity slack exceeds |
|---:|---:|---:|---:|---:|---:|
|312|353|15016|$4542340/113$|89|.0086758|
|624|295|15764|$17214288/419$|94|.0074172|
|1248|229|15940|$482185/12$|95|.0077777|

The claimed prefix tests are for whole intervals, not single lengths. In moving from $w$ to $W$ at old time $t$ the lower crossing estimate decreases with $L/(2w)$ up to $W/w$ for $2w\le L\le2W$. This follows from the factor $p^j$ and the $j$-power sum of a fixed normalized spatial list. Thus the lower bound $X$ at $2W$ applies throughout. For $W<6200$ use $2/L$. Otherwise $X>P(3/U)$, where $U\ge e^{t/6200}$ and $P(q)=(1+q^2/3)/(1+q)^2$. This gives $e^{-t\Delta_L}<1/U$ by the threefold tail. Lengths before the first widening are also covered by $2/L$.

## A shorter infinite tail at the sharper threshold

Use $J=1$. At the terminal corner $(w,B_0)$ let both purities be at least $P(q)$ with $0<q\le10^{-3}$. The three branches meet this condition. For $1\le j\le1.001$ define

$$
 m(j)=\frac{1+3(q/3)^{2j}}{(1+q)^{2j}},\qquad
 v=P^{-1}(m(j)),\qquad r=\log(3/q).
$$

The inverse uses $[0,3]$. The ordinary [power inequalities](propagation.md) give $m(j)$ on crossing in either direction, and the common inverse bound $q'=3(v/3)^j$ on simultaneous expansion. The spatial crossing by itself requires only the target physical length $2jw$ to be even.

Here $m(1)=P(q)$ and $m$ decreases, so $v\ge q$. Also $m(j)\ge(1.001)^{-4}>P(.01)$, hence $v<.01$. The useful point is to bound the loss of purity itself before inverting. Since $q\log(3/q)$ is increasing on this interval and $\log3000<9$,

$$
 0\le -m'(j)
 =2m(j)\left(\log(1+q)+r\frac{3(q/3)^{2j}}{1+3(q/3)^{2j}}\right)
 \le 2q(1+qr/3)\le 2.006q.
$$

For $0\le b\le.01$ we have $-P'(b)=2(1-b/3)/(1+b)^3>1.93$. Consequently

$$
 \log(v/q)\le(v-q)/q\le1.05(j-1).
$$

Put $r'=\log(3/q')$. As $1.05j<1.1$, this yields the invariant

$$
 r'-1.1\ \ge\ j(r-1.1)+(j-1)(1.1-1.05j)\ \ge\ j(r-1.1).
$$

In particular $q'\le q$ and $(r-1.1)/B_0$ cannot decrease under the step $w\mapsto w+2$, $B_0\mapsto j B_0$, $j=1+2/w$. All initial widths exceed 2000. The estimate $8<\log3000<9$ follows from $2.5<e<2.719$ by rational powers, for example by summing the exponential at one through degree six and using a geometric tail.

Every subsequent even $L$ equals $2u$ or $2u+2$ for an attained width $u$. At that step write $B_u$ for the current time and $r_u$ for the current log parameter. Crossing to $L$ alone gives

$$
 B_u\Delta_L\ge\log(3/v)\ge r_u-1.05(j-1)>r_u-1.1,\qquad j=L/(2u).
$$

Therefore the entire tail has a common lower bound exceeding $6.9/B_0$. The largest terminal time in the table is below $41085$, and $6.9/41085>1/6200$. Taking the minimum over three alternatives and their finite strictly bounded prefixes preserves the strict inequality for the infimum.
