# Magnetic basis and moment formulas for the periodic trials

The [short-ring](short-rings.md) and [intermediate-ring](intermediate-rings.md) calculations use the same angular identities. This note derives the factors that enter the trial norm and its first two energy moments.

The physical units are $J_{\rm exchange}=1$. All spins and magnetic labels here are integers. The auxiliary vector named $J$ below is unrelated to the physical coupling. The model is the periodic, pure bilinear isotropic spin-two chain with one bond per site, including the closing bond.

## 1. One tensor, magnetic signs and transposition

Let $V=\bigoplus_i \mathbb C^{d_i}\otimes V_i$ with the usual orthonormal basis. Use standard real raising coefficients $S_+|i,m\rangle=\sqrt{(i-m)(i+m+1)}|i,m+1\rangle$. Define $Y_{ij}^{sm}:V_j\to V_i$ by a unit Hilbert–Schmidt norm, spin $s$ under $S_a X-X S_a$, and positive highest entries

$$
 Y_{ij}^{ss}=\sum_{q=-j}^{i-s} y_q |i,q+s\rangle\langle j,q|,\qquad y_q>0.
$$

These exist for $|i-j|\le s\le i+j$. Indeed $[S_+,Y^{ss}]=0$ gives

$$
 \frac{y_{q+1}}{y_q}
 =\sqrt{\frac{(i-q-s)(i+q+s+1)}{(j-q)(j+q+1)}}.
$$

Then $Y^{s,m-1}=[S_-,Y^{sm}]/\sqrt{(s+m)(s-m+1)}$. The ladder algebra gives orthonormality. The dimension sum $\sum_s(2s+1)=(2i+1)(2j+1)$ exhausts the pair. This derivation uses no recoupling table. Equivalently the highest entries are

$$
 y_q=\frac{\binom{i+j-s}{j+q}}{\sqrt{g(i,j,s)\binom{2i}{i+q+s}\binom{2j}{j+q}}},\qquad
 g(i,j,s)=\sum_q\frac{\binom{i+j-s}{j+q}^2}{\binom{2i}{i+q+s}\binom{2j}{j+q}}.
$$

The expression follows by the same ratio, endpoints and normalization.

Write $R_i|i,q\rangle=(-1)^{i-q}|i,-q\rangle$. This is the $\pi$ rotation about $y$ (the symmetric product of $2i$ copies of the defining two-dimensional rotation) and $R_i^2=1$. Thus $R_iY_{ij}^{sm}R_j^{-1}=(-1)^{s-m}Y_{ij}^{s,-m}$. Transpose maps the highest tensor to a lowest tensor with positive entries. The signs of $Y_{ji}^{s,-s}$ from rotation are $(-1)^{i+j-s}$ on their support. Transpose also sends the lowering bracket to the negative raising bracket. Consequently

$$
 (Y_{ji}^{s,-m})^{\mathsf T}=(-1)^{i+j+m}Y_{ij}^{sm}.
$$

The two trials use real multiplicity matrices with $b_{ji}=(-1)^{i+j}b_{ij}^{\mathsf T}$ and the bond shift $K=4.76124821542906$. Define the physical matrices

$$
 A_m(i\alpha,j\beta)=2^{-48} b_{ij}(\alpha,\beta)\ Y_{ij}^{2m}/\sqrt5,\qquad -2\le m\le2.
$$

In standard coupling notation $Y_{ij}^{2m}/\sqrt5=C_{2m,jq}^{i,q+m}/\sqrt{2i+1}$ entry by entry. The coupling has the same covariance, and the coefficient at $m=2,q=i-2$ is positive by the highest-weight convention. The five squared Hilbert–Schmidt norms sum to $2i+1$ by orthonormality of the coupled states and are equal by covariance.

For the primitive polynomial map of [stationary_recheck.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/review/stationary_recheck.py), with $h=2+m$, input $b=j+q$ and $r=i+q+m$, the ordinary normalized Clebsch–Gordan entry equals

$$
 {\rm form}(i,j)_{h,b}
 \sqrt{\frac{\binom4h\binom{2j}b}{ {\rm one}(i,j)\binom{2i}r}}.
$$

The alternating contraction of $2+j-i$ pairs of variables is invariant by the determinant identity for the two-dimensional representation. The output has degree $2i$. At $h=4$ only the positive summand survives, and the row norm is exactly the computed normalization. The exchanged sign of $b$ now gives

$$
 A_{-m}^{\mathsf T}=(-1)^m A_m,\qquad
 T=\sum_m A_m\otimes A_m,\qquad T^{\mathsf T}=T .
$$

## 2. Folding $\mathrm{End}(V)$ and computing the scalar transfer

Identify $|u\rangle\langle v|$ with $|u\rangle\otimes|v\rangle$ on the real coordinate bases and extend linearly. The generators are $L_a=S_a\otimes1$, $R'_a=-1\otimes S_a^{\mathsf T}$, $D_a=L_a+R'_a$. This $D$ generates conjugation. The matrices $A_m$ transform by the physical spin-two representation. Therefore $T$ commutes with $D$ by contraction of one representation with its conjugate.

On applying $1\otimes R$, the generators become ordinary tensor-product spins and the transfer becomes $\sum_m(-1)^m A_m\otimes A_{-m}$. It commutes with the swap. In the original highest basis the conjugated swap acts by

$$
 (i\alpha,j\beta;s,m)\longmapsto (-1)^{i+j-s}(j\beta,i\alpha;s,m).
$$

To see the sign take $m=s$ and $q=-j$ before swapping. The matching term in the reverse ordering has $q'=j-s$. These two positive highest entries acquire relative sign $(-1)^{i-(j-s)}$ from the two rotations. Lowering preserves the phase. For distinct labels retain the unit combinations with coefficients $(1,e(-1)^{i+j-s})/\sqrt2$ for $e=\pm1$. Equal labels are present only at $e=(-1)^s$.

The scalar transfer between two ordered pairs uses the number

$$
 a_s(i,j,k,l)=\frac15\sum_{h=-2}^2
 \left\langle Y_{ij}^{ss},Y_{ik}^{2h}Y_{kl}^{ss}(Y_{jl}^{2h})^{\mathsf T}\right\rangle .
$$

Include $2^{-96} b_{ik}(\alpha,\gamma)b_{jl}(\beta,\delta)$ per term. Multiplication by the normalized parity vectors gives at most four contributions. Since the transfer commutes with swap, one can instead use the first output orientation and sum the input orientations with their signs, then multiply by $\sqrt{n_{\rm out}/n_{\rm in}}$, where $n$ counts distinct orientations. This is the square-root factor in the symmetric implementation. It also proves that the folded self-adjoint matrix has no residual parity-mixing entries.

[magnetic.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/magnetic.py) constructs the magnetic elements from the raising recurrence and uses signed squares $x|x|$. Multiplication is exact on signed squares. To add two terms one checks that the square root of the product of their squared magnitudes is rational by perfect-square tests on numerator and denominator, then uses the sign of the larger term.

## 3. Odd generator and vector normalization

Define $J_a=(L_a-R'_a)/2=L_a-D_a/2$. It exchanges the two parity spaces. On an ordered pair its squared length is

$$
 C_s=\sum_a J_a^2=\tfrac12[i(i+1)+j(j+1)]-\tfrac14s(s+1).
$$

The vector part between spins $t$ and $s$ is a scalar reduced coefficient times a canonical magnetic vector $H_{st}$. It vanishes unless $|s-t|\le1$ and $s+t>0$. This follows by tensoring with spin one. Multiplicity one for each admissible channel follows from the same highest-weight argument as §1. Normalize by

$$
 H^z_{st}(m)=
 \begin{cases}m&s=t,\\
 \sqrt{\max(s,t)^2-m^2}&s\ne t.\end{cases}
$$

Entries outside the magnetic ranges are zero. Commutation with the total raising operator gives $H^+=-[D_+,H^z]$, with entry from $|t,m\rangle$ to $|s,m+1\rangle$

$$
 H^+_{st}(m)=
 \begin{cases}
 \sqrt{(t-m)(t+m+1)} & s=t,\\
 -\sqrt{(t+1+m)(t+2+m)} &s=t+1,\\
 \sqrt{(t-m)(t-m-1)} &s=t-1 .
 \end{cases}
$$

Take $H_{st}^{-}=(H_{ts}^{+})^{\mathsf T}$. These expressions define vector components, since substituting them in $[D_\pm,H^\mp]=\pm 2H^z$, $[D_\pm,H^\pm]=0$ and the $D_z$ commutators gives the required identities. Summing $z,z$ and half each of $+,-$ and $-,+$ yields the scalar

$$
 f(s,t)=\sum_a H^a_{st}H^a_{ts}=
 \begin{cases}s(s+1)&s=t,\\
 (s+1)(2s+3)&t=s+1,\\
 s(2s-1)&t=s-1.\end{cases}
$$

Here and below a repeated Cartesian contraction is over $x,y,z$, with the magnetic convention just specified.

For the left generator $L$ the same-spin reduced coefficient is

$$
 l_s=\frac{s(s+1)+i(i+1)-j(j+1)}{2s(s+1)}
$$

for $s>0$, by dotting with $D$. Set $l_0=0$. Subtracting $D/2$ gives the diagonal coefficient of $J$ at $s>0$. For adjacent spins $L$ and $J$ have the same off-diagonal coefficient. Its sign is negative, since

$$
 \langle s,s|L_z|s+1,s\rangle
 =-\langle s,s|L_-|s+1,s+1\rangle/\sqrt{2s+2}<0 .
$$

Indeed $\langle s,s|D_-=0$ and $[L_z,D_-]=-L_-$. The numerator before the minus sign is strictly positive by the two highest tensors in §1, which have overlapping entries after lowering the first factor. If $w_r$ denotes the squared reduced coefficient between $r-1$ and $r$, then $L^2=i(i+1)$ gives

$$
 (s+1)(2s+3)w_{s+1}+s(2s-1)w_s=i(i+1)-s(s+1)l_s^2 .
$$

The bottom transition has $w_{|i-j|}=0$. Substitution in this first-order recursion gives

$$
 w_r=\frac{((i+j+1)^2-r^2)(r^2-(i-j)^2)}{4r^2(4r^2-1)}\quad (r>0).
$$

At $s=0$ the relation is $3w_1=i(i+1)$ when $i=j$ and includes the trivial zero-spin case. Folding does not change these coefficients. Under interchange of the labels the diagonal part of $J$ changes sign, the off-diagonal part is unchanged, and the two parity signs have exactly the compensating relative sign when the parity reverses. All allowed nonzero entries therefore connect identical ordered labels between opposite parities. This proves the sparse structure.

The magnetic program separately evaluates $\langle Y^{sm},(S_a Y^{th}+Y^{th}S_a)/2\rangle$ for $a=z,+$, including forbidden transitions, and compares the signed squares with the formulas above. It verified 12298 entries through spin five, and 256795 through spin ten.

## 4. Local insertions and the adjacent pair

Take the physical trial vector with components $\mathrm{Tr}(A_{m_1}\cdots A_{m_N})$. For a real symmetric physical observable on $k$ sites, insert its coefficient matrix between the two strings of $A$ matrices in the ordinary contraction. The unmarked transfer is $T^k$. The covariance equation

$$
 [L_a,T]=\sum_{m,n} (S_a)_{nm} A_n\otimes A_m
$$

implements an insertion on the first string. The commutator on a product marks the total spin of that substring by Leibniz's rule. Though one magnetic spin matrix is imaginary, the scalar products in use here have real symmetric coefficient matrices. For the single bond $h=\mathbf S_1\cdot\mathbf S_2$ write

$$
 F_a=[L_a,T]=[J_a,T],\qquad B=\sum_a F_a F_a .
$$

On an invariant transfer $X$, define

$$
 {\cal A}(X)=\tfrac12\sum_a [J_a,[J_a,X]]-6X
 =\tfrac12(CX+XC)-6X-\sum_a J_a X J_a .
$$

This is unchanged if $J$ is replaced by $L$ in the commutators. Indeed $[D_a,X]=0$ and $[D_a,J_a]=0$ for each fixed $a$. Since $h=(\mathbf S_1+\mathbf S_2)^2/2-6$, we have $B={\cal A}(T^2)$ and the transfer of its physical square is $V={\cal A}(B)$. In the ordered, unfolded version one may equivalently use $L$ throughout and $C=i(i+1)$ for that generator.

The transfer $W$ of the adjacent anticommutator $h_{12}h_{23}+h_{23}h_{12}$ is

$$
 W=\sum_{a,b} F_a\big([J_a,F_b]+[J_b,F_a]\big)F_b .
$$

To obtain this, first use $L$ in the two inner brackets. The $D$ terms vanish in the sum of brackets, by the antisymmetry of $[D_a,F_b]$ in $a,b$. Set

$$
 P=\sum_a F_a J_a,\qquad Q=\sum_a J_a F_a,\qquad U_b=\sum_a F_a J_b F_a .
$$

Distributing the four products gives

$$
 W=PB-BQ+\sum_b(U_bF_b-F_bU_b).
$$

This also works in the unfolded formula with $J$ replaced by $L$. In the symmetric folded calculation the Cartesian $F_a$ are skew-adjoint, $B$ and $U_b$ are self-adjoint and $P^\dagger=-Q$. Therefore

$$
 W=W_0+W_0^\dagger,\qquad W_0=PB-\sum_b F_b U_b .
$$

The adjoint on real reduced scalar blocks is the transpose. The nested exchange contribution and its sign follow directly from this identity.

In the following formulas suppress the parity index, which must change at each vector insertion. Put $G_{st}=J_{st}T_t-T_sJ_{st}$ in reduced coordinates. Here $J_{st}$ is the sparse reduced coefficient from §3. Then $F^a_{st}=G_{st}\otimes H^a_{st}$, $G_{ts}=-G_{st}^{\mathsf T}$, and

$$
 B_s=\sum_t f(s,t)G_{st}G_{ts},\qquad
 V_s=\tfrac12(C_s B_s+B_s C_s)-6B_s-\sum_t f(s,t) J_{st}B_tJ_{ts}.
$$

The first formula cannot be read as the physical operator square of a negative-energy shift. It is the transfer of a single physical bond.

## 5. Recoupling and a calculation without the recoupling quotient

For every allowed path $s,u,v,t$ the object $\sum_a H^a_{su}H^b_{uv}H^a_{vt}$ is a vector with index $b$. Multiplicity one makes it a scalar multiple of $H^b_{st}$ for $s,t$ compatible with a vector. Only those cases are needed. To obtain the multiplier, set $b=z$, let $m=s$ when $s=t$ and $m=0$ otherwise, and abbreviate $Z=H^z$, $P^+=H^+$. Then

$$
 r(s,t,u,v)=
 \frac{
 Z_{su}(m) Z_{uv}(m) Z_{vt}(m)
 +\frac12 P^+_{su}(m-1) Z_{uv}(m-1) P^+_{tv}(m-1)
 +\frac12 P^+_{us}(m) Z_{uv}(m+1) P^+_{vt}(m)
 }{Z_{st}(m)} .
$$

This denominator is nonzero on the allowed cases. Retain the square-root signs even when magnetic components are negative. In particular, for the second part of $W_0$ the magnetic loop is $s,t,u,v,s$ and the coefficient of $G_{st}G_{tu}J_{uv}G_{vs}$ before its minus sign is $f(s,t) r(t,s,u,v)$.

For a fully separate computation of $W_0$ we can start at any $m$ in the $s$ representation and evaluate

$$
 c(s,t,u,v;m)=
 \sum_{\alpha,\beta=-1}^{1} d_\alpha d_\beta\enspace
 H^\alpha_{st}(m-\alpha)
 H^\beta_{tu}(m-\alpha-\beta)
 H^{-\alpha}_{uv}(m-\beta)
 H^{-\beta}_{vs}(m),
 \qquad d_0=1,\qquad d_1=d_{-1}=\tfrac12 .
$$

Use $H^0=Z$, $H^{\pm1}=H^\pm$. This is just the nine terms in the original Cartesian contraction expressed in raising, lowering and diagonal components. [magnetic.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/magnetic.py) checks equality to $f(s,t)r(t,s,u,v)$ by exact radicals, for every one of the 7902 magnetic loops with total spins through 20. The [short-ring script](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/short_rings.py) uses only the nine-term expression at $m=s$. It forms

$$
 (W_0)_s=\sum_t G_{st}\left[f(s,t)J_{ts} B_s-\sum_{u,v} c(s,t,u,v;s) G_{tu}J_{uv}G_{vs}\right].
$$

Thus any error specific to the recoupling quotient need not propagate into this moment check.

For a scalar shift $K$ per bond, write $B',V',W'$ for the shifted transfers. Expanding each physical product gives

$$
 \begin{aligned}
 B'&=B+KT^2,\\
 V'&=V+2KB+K^2T^2,\\
 W'&=W+2K(BT+TB)+2K^2T^3 .
 \end{aligned}
$$

These are identities before taking any trace. In particular the coefficient of $K^2 T^3$ is two.

## 6. Eigenvector projections and all separation counts

Let $x$ be an exact real unit eigenvector of $T_s$ with eigenvalue $\lambda$. Put $Y_t=J_{ts}x$, $Z_t=G_{ts}x=\lambda Y_t-T_tY_t$ and $D=\sum_t f(s,t)J_{st} Z_t$. Then

$$
 B_s x=\sum_t f(s,t)J_{st} T_t Z_t -T_s D.
$$

Writing $b=x^{\mathsf T} B_s x$, the remaining two diagonal quantities in the symmetric evaluator are

$$
 \begin{aligned}
 x^{\mathsf T}V_sx&=(C_sx)^{\mathsf T} B_s x-6b+
       \sum_{t,u} f(s,t) f(t,u)\Vert G_{ut}Y_t\Vert^2,\\
 x^{\mathsf T}W_sx&=-2 D^{\mathsf T} B_s x
 -2\sum_{t,l,u} f(s,t)r(s,t,l,u)
       (J_{ul} Z_l)^{\mathsf T} G_{ut} Z_t .
 \end{aligned}
$$

For the first, substitute $B_t=-\sum_u f(t,u) G_{ut}^{\mathsf T}G_{ut}$. For the second use $P^\dagger=-Q$ and take the equal diagonal expression from $\sum_b U_bF_b$ in §4. This uses $G_{sl}=-G_{ls}^{\mathsf T}$. The terms added to the diagonal $V$ and $W$ after centering are $2Kb+K^2\lambda^2$ and $4K\lambda b+2K^2\lambda^3$. Using approximate columns in these identities requires additional error bounds.

The norm, first moment and second moment of the trial vector before dividing by its squared norm are

$$
 \begin{aligned}
 q_n&=\mathrm{Tr}(T^n),\\
 m_n&=n\mathrm{Tr}(B'T^{n-2}),\\
 z_n&=n\mathrm{Tr}\left(V'T^{n-2}+W'T^{n-3}
     +\sum_{j=0}^{n-4}B'T^j B'T^{n-4-j}\right).
 \end{aligned}
$$

The trace is over all ordered virtual pairs, or over folded blocks with multiplicities $2s+1$. For $n\ge4$, distinguish the first bond in the ordered square. There is one coincident bond, two adjacent bonds and $n-3$ remaining bonds, including just one opposite bond at $n=4$. Cyclicity combines the two adjacent terms as written. This counts the periodic seam.

In an exact eigenbasis the separated sum in a block becomes

$$
 \sum_{a,b} (B'_{ab})^2
   \sum_{j=0}^{n-4}\lambda_a^j\lambda_b^{n-4-j}.
$$

The contribution with at least one selected index is twice the one-sided sum minus the contribution with both indices selected. With $X$ the selected columns, $P=X^{\mathsf T}B'X$, $L=\mathrm{diag}(\lambda_a)$ on these columns, set $D_0=B'X$ and $D_{j+1}=T D_j+(B'X)L^{j+1}$. Then $\langle B'X,D_{n-4}\rangle_F$ is the one-sided sum. The exact double-selection entries start at $P_{ab}^2$ and update by multiplying by $\lambda_a$ and adding $P_{ab}^2\lambda_b^{j+1}$. The omitted contribution with two unselected indices still needs a bound.

The direct implementation in [short_rings.py](../verification/research/integer-spin/2026-12-12_yuand17_2236626c/workers/local/short_rings.py) uses no eigenvalues. Define $\mathcal D_k=\sum_{j=0}^{k-1}T^j B'T^{k-1-j}$. For $a=\lfloor k/2\rfloor$ and $k\ge2$,

$$
 \mathcal D_k=\mathcal D_a T^{k-a}+T^{k-a}\mathcal D_a+
 {\bf 1}_{k\ {\rm odd}} T^a B'T^a .
$$

The separation term is $\langle B',\mathcal D_{n-3}\rangle_F$.
