# Tighter insertion bounds for the 146-site check

**Finite certificate.** [cp988.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/cp988.py) checks the [input of bond dimension 988](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/b988.json) of SHA-256
`a952ac19db2f40c2b0ed5a11bdb2317a8f8b6cbf5cb170d42828f478b4035a9a`. Use $\kappa'=4.76124821542906$, $Y=h+\kappa'I$ and the letter convention of [the magnetic basis](magnetic.md). The conclusion concerns the unrescaled tensor, with no additional optimization, similarity or division by its transfer eigenvalue. On the entire virtual Hilbert–Schmidt space, hence also on each invariant block, one has

$$
 \Vert T\Vert\le1.011,\qquad \Vert B\Vert\le1.041,\qquad
 \Vert V\Vert\le4.201,\qquad \Vert W\Vert\le8.495.
$$

Here the four operators are the transfer with identity on one site, $Y$ or $Y^2$ on two sites, and $Y_1Y_2+Y_2Y_1$ on three sites. The checker uses all 41 directed legs. It does not use a relation to any other proposed tensor.

## Normalization and error

The integer block $b_{ij}$ in the file is extended by $b_{ji}=(-1)^{i+j}b_{ij}^{\mathsf T}$ for $j>i$. The normalized block is $b_{ij}/(2^{48}\sqrt{2i+1})$. In the primitive angular basis from [stationary_recheck.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/stationary_recheck.py) the coefficient is divided again by $\sqrt{c_{ij}}$, where $c_{ij}$ equals the common squared norm of the primitive magnetic row in orthonormal coordinates. The code checks these identities through all rows. The action of the second virtual representation is the conjugate. No further leg sign occurs after extending $b$. Both original labels run from zero through nine.

To evaluate the positive test, round the coefficient $b_{ij}/(2^{48}\sqrt{(2i+1)c_{ij}})$ towards zero on the $D^{-1}=2^{-160}$ grid using integer square roots. The squared Frobenius error summed over all virtual and physical indices is at most

$$
42\cdot19\cdot30^2\ 2^{30}/D^2<2^{-260}.
$$

Indeed each multiplicity dimension is at most 30, the sum of squared angular entries is $(2i+1)c_{ij}$ and $c_{ij}<2^{30}$. The exact sum of squared letter norms is $\sum_{i,j}\Vert b_{ij}\Vert_F^2/2^{96}<10^4$, checked on the integers. Thus every exact or rounded letter has operator norm at most 101. For any of the tested one- or two-site insertions, replacing the letters successively on both sides of each word contributes at most

$$
 625\cdot81\cdot4\cdot101^3\ 2^{-130}<10^{-25}
$$

in induced norm. The factors use at most $5^4$ pairs of physical words and $\Vert Y\Vert<9$. Rounding may break reflection symmetry of the trial but preserves angular covariance, and no reflection property is needed for these positive tests.

## Order tests

Use [the positive-map argument](local-maps.md) including its absolute-value interpolation. The exact one-site Gram entry is $c_{ij}$. For the two sites of one bond, use $2h$ in the physical binomial basis and form its five scaled projectors $P_j$ by integer interpolation. The code checks the spectral equations, ranks, scaled idempotence and completeness, then forms

$$
 \sum_j |10^{14}\kappa'+(10^{14}/2)(j(j+1)-12)|^m P_j
$$

for $m=1,2$. In the second test the resulting numerator is also compared with the direct shifted square. Contract the two-site word with the exterior lowest magnetic row, with the two physical binomials and the input virtual binomial in the scalar product. This yields the exact terms of the completely positive map on invariant inputs. Weighting the reverse terms by the output multiplet size and dividing by the input multiplet size gives its Hilbert–Schmidt adjoint.

Each proposal is rounded to an integer matrix and subjected to the two exact congruence checks of [the positive-map argument](local-maps.md) on all ten virtual spins. The three thresholds are $101/100$ for the ordinary transfer, $26/25$ for the absolute insertion and $21/5$ for the squared insertion. Positivity of the input order unit and strict domination by its target multiple both passed in every block. No convergence or residual assertion on the preliminary floating iterations is needed.

Restoring the error above gives the stated first three bounds, using $\Vert\Phi_Y\Vert\le\Vert\Phi_{|Y|}\Vert$. Applying the outer-factor inequality to the two ordered three-site terms gives $2(1.011)(4.201)=8.494422<8.495$.

## Replay

Run [cp988.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/cp988.py) with single-threaded BLAS as described in the [reproduction instructions](../verification/README.txt). The [recorded calculation](../verification/research/integer-spin/2026-12-12_LWKJJONAK_c858e61a/logs/cp988.log) bounds local insertions. A periodic moment also requires the trace estimates in the [intermediate-ring proof](intermediate-rings.md).
