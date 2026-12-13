# Arithmetic of the 1573-dimensional periodic trial

The application is the zero-field spin-two Heisenberg ring with unit bilinear exchange at 224, 312 and 336 sites. The physical insertion adds $\kappa=4.76124819623059$ per bond. The shift $K=4.76124821542906$ enters later in the energy comparisons. We use the Hilbert–Schmidt norm for matrix vectors and its induced norm for transfer maps. The [local map estimates](local-maps.md) supply $\Vert\Phi_M\Vert\le1.011\Vert M\Vert$ on one site and the physical table comparisons. The [long-ring proof](long-rings.md) uses the results below.

## Ordinary matrix

In [core.py, lines 112–175](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/core.py) the gauge is fixed by $G/2^{120}$. For inverse numerator $H$ with denominator $b$ and $p=2^{120}$, the next numerator is $H(2pbI-GH)$ with denominator $pb^2$. With $\eta<2^{-120}$ bounding the residual of the scaled product after two steps, the inverse correction acts on the right of the approximate normalized leg. Its error plus the entry floors is below $64\eta/(1-\eta)+43\cdot2^{-128}<2^{-110}$. In the first marginal a product changes by at most $130\cdot2^{-110}$. The five neighbors and reverse dimension ratio at most five fit the added $10^{-15}$. Taking three square roots of the squared Frobenius norm of the fourth power bounds the largest eigenvalue of a positive block. The forward bound below four gives $\Vert A_m\Vert<2$.

In [integer_blocks.py, lines 62–127](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/integer_blocks.py) the endpoint $r=-k-m$ contributes precisely for $-h\le r\le l-s$. The triangle inequalities ensure both magnetic indices remain valid even at equality. For output and input orbit indicators $x,y$, the representative-row result gains $2^{(x-y)/2}$. The second orientation occurs exactly for $y=1$ and has sign $\sigma(-1)^{l+h-s}$. For $j=k$ the fixed diagonal occurs only at $\sigma=(-1)^s$. Each orbit update has distinct row and column indices. Two orientations accumulate in separate updates. The empty $(20,-1)$ sector needs no matrix test.

Put $G_0=2^{48}=M^2$ with $M=2^{24}$. The floor of the angular magnitude on the $2^{-128}$ grid is below 23, hence the true magnitude is below 23 as well. Rounding the weighted and unweighted legs gives errors below $1/G_0$ each and integer magnitudes at most $47G_0,2G_0$. Writing the numerators as $pM+u,qM+v$ with nonnegative remainders, signed floor division gives

$$
\left\lfloor\frac{(pM+u)(qM+v)}{G_0}\right\rfloor
=pq+\left\lfloor\frac{pv+qu+\lfloor uv/M\rfloor}{M}\right\rfloor .
$$

The leading and crossed terms are bounded by $94M^2$ and $49M^2+M$. The two factor errors and the product floor cost at most $51/G_0$ per orientation. This leaves slack in $120/G_0$ per entry, including a term skipped because its rounded angular coefficient vanished.

Lines 153–263 of the same file use $D=2^{26}$ and $J_{\ast}=2^{25}$. Conversion of the thin columns from the $2^{-45}$ grid to binary64 and then to the $2^{-110}$ grid is exact. Their Gram defect is computed with Python integers. The rounded deflation numerator $4T_{48}-J_0V_0^{\mathsf T}$ is on scale $2^{50}$, so shifting by 24 with the half-unit offset gives scale $D$. The error is at most

$$
e=n\left(\frac1{2D}+\frac{120}{G_0}\right)
 +\frac{\sqrt{nk}}{2J_{\ast}}\Vert V\Vert_F .
$$

The ordinary Frobenius reading uses a separate rounding without deflation. The proposal buffer is split into two disjoint integer arrays. The first contains the transposed lower factor, the second the freshly assembled deflated matrix $M_0$. Thus the checked rows belong to $M_0^{\mathsf T}$ and $L_0$. In a product against a row panel ending at index $h-1$, columns from $h$ onward vanish in that panel of $L_0$. The shortened dot is exact, including the last partial panel. Diagonal panels are counted in full and strictly lower panels twice. For $O=\lceil0.844^2D^2\rceil$ and the reported scaled Frobenius residual $\eta_G$ of $M_0^{\mathsf T}M_0+L_0L_0^{\mathsf T}-OI$, positivity and $QU=0$ yield

$$
\Vert QTQ\Vert\le\Vert T-UV^{\mathsf T}\Vert\le\sqrt{O/D^2+\eta_G}+e .
$$

Before the row tests, a chunk has at most $256(2D)^2=2^{62}$ squared mass. At most 67 chunks each passing $4D^2$ can enter a row sum. The tested row norms bound each subsequent dot's absolute mass by $D^2=2^{52}$, so even the two Gram products together stay within $2^{53}$. The subtraction and shift in deflation stay below $2^{59}$. For a residual panel of $m$ entries, the upward shift-and-ceiling procedure in lines 50–60 leaves squares summing to at most $m2^{2k}<2^{62}$ with $k=\lfloor(62-\mathrm{bitlength}(m))/2\rfloor$. Scaling the upward integer square root back gives an upper bound.

## Magnetic arithmetic and omitted terms

[proposal6.py, lines 28–91](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/proposal6.py) defines the actual 12 rows of response coordinates on the $2^{-110}$ grid. Each signed high word is combined with a nonnegative low word in arbitrary precision. The original solver's accuracy is immaterial. In [magnetic.py, lines 145–204](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/magnetic.py) the angular floors have scale $2^{128}$. The shifts by 176 and 158 bits respectively leave the Kraus and embedded entries at scale $2^{80}$. With $B=2^{20}$ and $u=B^{-4}$, the entry error is below $2u$ since $2^{-110}+1000\cdot2^{-128}<u$. The full matrix error is below $2\cdot1573u<3\cdot10^{-21}$, doubled when adding a refinement.

Lines 23–121 retain digit bands zero through six. The omitted pairs are $(3,4),(4,3),(4,4)$. For at most 1000 products per entry their absolute tail plus the two discarded carry remainders is bounded by

$$
1000(2B^{-5}+B^{-6})+\tfrac12(B^{-5}+B^{-4})<u .
$$

Subsequent carries preserve the retained sum, including negative ties. At most five digit pairs hit one band per product. Since $5000B^2+5001B<2^{53}$, induction bounds the carries by $5001B$ and all accumulations fit. The bound holds across the chunks in [wide6.py, lines 115–190](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/wide6.py), where the same output is updated repeatedly. A fixed letter has disjoint magnetic rectangles. The whole-vector multiplication error is therefore bounded by $\delta=1573u<1.31\cdot10^{-21}$. A single dot uses at most $221^2$ entries per rectangle. The batched dot uses panels of 2048 and accumulates at most $1573^2B^2<2^{63}$ per digit pair. Python integers restore the powers of $B$.

For a fixed edge the physical labels have distinct pairs and common difference, hence the exact physical norm is the maximum coefficient magnitude $m$. Write $s$ for their absolute sum and $b,e$ for the input center norm and error. The exact edge transports error by at most $1.011me$. Flooring the physical coefficients adds at most $1.011ub$. The two Kraus replacements and two products add at most

$$
(s+5u)(1.3\cdot10^{-20}b+4\cdot10^{-21})
$$

because $(3+3\cdot10^{-21})\delta<4\cdot10^{-21}$. The per-edge charges in lines 140–145 dominate these terms except for the tiny constant $5u\cdot4\cdot10^{-21}$. Even 200 such constants plus $\delta$ fit the per-destination $2\cdot10^{-21}$. The identity charge in [measure4.py, lines 18–40](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/measure4.py) covers five diagonal letters. The one-ended connector in [tile_ops.py, lines 88–97](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/tile_ops.py) pays $|c|e+3\cdot10^{-21}+2u(b+e)$.

The left wing applies adjoints in site order and the right wing applies direct maps in reverse order. A direct letter sends $(r,q)$ to $(r+a,q+b)$, and the adjoint reverses this change. A source outside the virtual slices contributes zero. Opposite wing charges select the same output charge in the pairing. For connector $C$, centers $X_i,Y_j$ and errors $e_i,f_j$, the bound in `wide6.py` lines 192–231 expands as

$$
\sum_i e_i\left\Vert\sum_j C_{ij}Y_j\right\Vert_F+
\sum_j f_j\left\Vert\sum_i C_{ij}X_i\right\Vert_F+
\sum_{ij}|C_{ij}|e_i f_j .
$$

Both combined norms come from exact Gram products. The connector extra padding is harmless. The separate $10^{-23}$ physical error covers the full table, including omitted positions. Indeed $1.011^5\ 2^{-81}<10^{-23}$, and [physical_low.py, lines 70–105](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/sources/physical_low.py) includes the full compressed norm even where the exact target vanishes.

[measure6.py, lines 50–104](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/measure6.py) gives the coefficient of $Q_{11}$ on the zeroth vector in the second residual as $-a_1/a_0^2$, alongside $Q_{12}/a_0$ and $Q_{22}/a_0^2$. The first vector gets $Q_{11}/a_0$. Both sides use the same nominal coefficients, and residual norms use exact quadratic forms. The base has $9+9+8+5+5=36$ pairings. [measure4b.py, lines 73–111](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/energy/measure4b.py) adds $2+9+4$ for each of the 13 signed roots. In comparison mode it recomputes these entries. [recheck.py, lines 333–353 and 377–461](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/long2/recheck.py) charges physical discrepancies separately in the residuals and pairings. The missing small-root pairings receive symmetric bounds.

## Signed products and archived evidence

[strict.py, lines 24–105](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/strict.py) range-checks inputs before narrowing. [intdot.py, lines 27–38](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/intdot.py) packs contiguous inputs and allocates the padded output stride. [intdot.cpp, lines 16–70](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/intdot.cpp) sign-extends each right factor, multiplies the signed low 32 bits in each 64-bit lane, and reloads prior sums after each 128-term tile. The last columns are padded with zeros, the remaining rows use height one and the final inner tile uses its actual depth. The absolute-mass bounds above apply to every partial sum.

The two measurement hashes agree with [merge.log](records/merge.log) and [long_signs.py, lines 20–23](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/long_signs.py). The six ordinary and seven response [strict logs](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/results/strict/logs) report success with matching source hashes for the three kernel and driver files. All 42 ordinary labels appear. The eight thin-column digests and all 38 response base and coordinate identifiers agree with the [proposal index](records/proposal_index.json). Each response log also identifies its base and coordinates.

**Reproducibility limitation.** The strict driver compares full records in the original run, but its logs omit the hashes of those comparison files. [verify.py, lines 73–78](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/replay/verify.py) checks the successful labels. One cannot reconstruct the exact Gram residuals or the additional 15 signed pairings from those log lines alone.
