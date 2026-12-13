# The sharper finite calculation

Under the [spectral hypotheses and four finite bounds](propagation.md), the [rational checker](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/powers2/fresh.py) gives

$$
 \boxed{\quad\Delta_L>J/6200\qquad (L\ge4\ \text{even}) .\quad}
$$

Here $\Delta_L$ is the full physical first gap in the original units. Below divide the energies by $J$.

## 1. Independent starting inequalities

Apply the [thermal damping inequality](propagation.md) at 224 from 8 to 448, the spatial power bound with exponent $39/28$, and the same damping inequality again at 312. The checker compares the pressure at 448 directly to $e^{448D}(1+96 e^{-896/312})$ with $D=261\cdot10^{-6}$. The upper coefficient 96 is used exactly. The energy columns in the following table are multiplied by $10^6$.

| $n$ | $D$ | $v$ | $d$ | $\tau$ | $B$ | $w_1$ | $V$ | $p$ | $s$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|312|261|96|392|966|1210|452|24.11|.445|.387|
|624|130|24.11|210|1528|2184|838|10.65|.572|.399|
|1248|50|10.65|100|2596|4114|1632|6.12|.664|.438|

At each row the checker forms a rational upper $M$ on $e^{\tau d}(1+v e^{-2\tau/n})^2-1$. It verifies all three strict inequalities

$$
 M e^{\tau/n}<V,\qquad
 p<(1+M e^{(\tau-B)/n})^{-2},\qquad
 s<e^{-2Bd}(1+v e^{-4B/n})^{-2}.
$$

Thus if $a_{2n}<2D-d$ the *next* pressure uses the rounded-up $V$. Otherwise the *present* thermal purity uses the tighter $M$ at $\tau$, with damping to $B$. In particular one need not replace $M$ by $V e^{-\tau/n}$ inside that purity bound. The spatial purity uses the parent coefficient $v$. The three acceptance margins, rounded down to units of $10^{-6}$, were respectively $(5976,238,253)$, $(11702,836,588)$ and $(11152,1183,1182)$. As before $a_{2496}\ge0$ excludes the final continuation. The alternatives are exhaustive even at equality.

## 2. Arithmetic independent of the earlier real-power library

The [alternate arithmetic](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/scalar_recheck.py) proposes a decimal approximation to $x^{a/b}$ and verifies the resulting two endpoints by the integer-power inequalities $l^b\le x^a\le u^b$. A bound on a positive integer power is obtained by exponentiation by squaring with directed integer mantissas. After a positive integer product, dropping low bits and increasing the binary exponent preserves a lower bound. Taking the ceiling instead preserves an upper bound. These invariants apply to every multiplication, including squaring. The starting mantissa bounds are direct integer floors and ceilings after a binary shift. The final comparisons align binary exponents by integer shifts. The only role of decimal arithmetic is to find endpoints for testing.

The upper exponential routine scales the absolute argument to $[0,1]$, sums exactly through degree 28, and bounds the tail by twice term 29. For negative arguments it takes the reciprocal of the positive lower sum. All subsequent squarings round up. The fresh verifier forms intermediate lower moments on a $10^{-15}$ grid. For each inverse it searches for a grid upper $u$ with $p(1+u)^2\ge1+gu$ and rechecks the chosen endpoint. Either $g$ is the fixed upper exponential ratio at the intended physical width, or $g=u/3$ and the inverse stays in $[0,3]$ at $p>1/4$. No accuracy assumption on a root finder enters.

## 3. Every even length

The first increase is from $n$ to $w_1$ at time $B$. Thereafter the aspect ratio $z=B/w_1$ stays fixed. At width $w$, use $W$ nearest even to $1.01w$ with upward ties, and $j=W/w$. The two directions follow the [simultaneous update](propagation.md), including the intermediate cap $e^{-z/j}$ when inverting the thermal lower bound at the increased width. All step thresholds are tested with true ratios of the integer widths.

For even $2w\le L\le2W$, let $X$ be the certified thermal crossing at $2W$ at the old time $zw$. Both crossing factors are nonincreasing in $L/(2w)$, so this same $X$ applies throughout that interval. With $C=6200$, when $W<C$ the fixed-size bound gives $\Delta_L>1/C$. When $W\ge C$ the script tests

$$
 X>P\big(3/U\big),\qquad
 U\ge e^{zw/C},\qquad
 P(q)=\frac{1+q^2/3}{(1+q)^2}.
$$

The use of an upper exponential inside the reciprocal is conservative since $P$ decreases on $[0,3]$. The multiplicity inverse gives relative tail below $3/U$. At least three equal largest excited weights imply $e^{-zw\Delta_L}<1/U\le e^{-zw/C}$. This also covers $L\equiv2\pmod4$, since the crossing does not require a trace at $L/2$. Lengths below $2w_1$ use $w_1<C$ and $\Delta_L\ge2/L$.

At the terminal width the two purities exceed or equal $P(1/1000)$. The [local invariant](invariant.md) gives a lower bound $\Phi(1/1000)/T_f$ at all subsequent even lengths. The script tests

$$
 .001\exp\big(8.001+(.001)^{3/4}/2\big)<3,
$$

equivalent to $\Phi(.001)>7$, and checks $T_f<7C$. This closes the tail without further computations.

| First width | Simultaneous steps | Terminal width | Terminal time below | $7C$ |
|---:|---:|---:|---:|---:|
|452|353|15016|40198|43400|
|838|295|15764|41085|43400|
|1632|229|15940|40183|43400|

Run `python -B fresh.py 6200` with assertions enabled in the directory containing the script. Compare the [recorded output](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/audit/logs/fresh.log) with the [independent calculation](tail.md).
