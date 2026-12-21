# Exponential separation and instability of bilinear Gram extensions

At one copy, symmetric and reflected triangular Gram extensions agree on diagonal inputs and have the same flattening ranks, with or without right centering. At width $w\ge 3$ and power $N\ge 1$ the triangular endpoint requires $w^N$ labels over the reals and with integral site maps on rational coefficients. The real symmetric threshold holds outside a finite exceptional set per power. An explicit rational example attains it with a large lower bound on the aggregate product of site-map norms.

This project extends the recovery results in Section 6 and Appendix C of Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1).

The finite exceptional set depends on the power and its union is at most countable. See [expansion rates](rates.md) for the general growth law.

| Question | Conclusion |
| --- | --- |
| A fixed $N\ge1$ | The real symmetric threshold holds outside a finite set depending on $N$. A countable union cannot decide a specified rational point. |
| A specific rational value | The prime argument at $t=1/10$ gives the [882-label example](#aggregate-norm-bound-for-exact-recovery). |
| Every real $t$ | The root rate is $w^2/r$ away from $0,2$ and $w$ there. These are [additional Lean proofs](Proofs/RealPath.lean). |

## Aggregate norm bound for exact recovery

Write $w=d+2$ for the feature width in Lean and $F_t=tS+(1-t)\Delta$, where $S$ is the symmetric polarization and $\Delta$ reflects the upper triangle. Apply the same optional right centering to both. Let $T$ be a finite nonempty token set and $d,N,m,q$ be nonnegative integers.

Suppose real site maps recover the full ordered product exactly from the token-contracted $N$th tensor power of $F_t$. Label $j$ selects the first-input map $A_j$ and the output map $L_j$. The second-input map $B$ is common to all $m$ labels. Use Euclidean operator norms and set

$$
K=\lVert B\rVert_{\mathrm{op}}\sum_{j=1}^{m}\lVert A_j\rVert_{\mathrm{op}}\lVert L_j\rVert_{\mathrm{op}},
\qquad n=w^N.
$$

Let $R$ count length-$N$ feature words over $\{0,\ldots,w-1\}$ with fewer than $q$ nonzero letters. Choosing their positions and values gives

$$
R=\sum_{i=0}^{q-1}\binom{N}{i}(w-1)^i.
$$

For $0<t\le 1$ and every cutoff $q$ satisfying $mR<w^N$, [the instability theorem](Challenge.lean#L220) gives

$$
K\ge\sqrt{\frac{w^N-mR}{w^N-R}}\left(\frac{\sqrt{2}}{t}\right)^q.
$$

Exact recovery forces $m\ge 1$, so the strict cutoff makes the denominator positive. The estimate applies to the aggregate $K$. It gives neither a lower bound for each individual map nor an estimate of rounding error.

At centered width 64, $N=10$ and $t=1/10$, [the label theorem](Challenge.lean#L236) gives the exact minimum $m=882$. Taking $q=8$ gives $R=486061044479452$ and $882R<64^{10}$. At this minimum, [the norm example](Challenge.lean#L240) gives $K>1260000000$.

## The diagonal restriction stops at one copy

Apply [`same_diagonal`](Challenge.lean#L195) at a single copy. The generic conclusion in [`generic`](Challenge.lean#L204) allows exceptions depending on $N$, and [`simultaneous`](Challenge.lean#L209) controls their union. The special rational example [`tenth_power`](Challenge.lean#L236) uses a separate arithmetic argument. Its [`norm_example`](Challenge.lean#L240) estimate concerns the aggregate product of norms.

Let $F_t=tS+(1-t)\Delta$, with symmetric $S$ and reflected upper triangle $\Delta$. All three ranks are $(sw,sw,r_c)$ for $s>0$ tokens. Only $t=1$ is symmetric. At a single copy the two orientations of an off-diagonal pair carry coefficients $2-t$ and $t$ relative to $S$. Their sum is fixed. For $z=e_0\otimes e_0+e_1\otimes e_1$ and $U=S(e_0,e_1)$, the square difference on $(z,z)$ is $2(1-t)^2U\otimes U$. Pure powers still agree.

Real recovery forces the common second map to have trivial kernel because the target detects every nonzero second input. With that invertible map fixed, set its transformed input to one token and the all-zero word. The triangular tensor supplies at most one dimension per label against $w^N$ target dimensions. Integer row differences attain this lower bound. The symmetric endpoint uses [integer recovery](../Shared/SliceCore/IntegralSolution.lean).

At each positive power the exceptional parameter set is finite. The union over powers is countable. A specific rational example needs a separate argument. For $t=1/(1+k)$, a prime dividing $k$ but not $2w$ preserves the symmetric test up to a unit after clearing denominators. At centered width 64, $p=3,k=9,N=10$, the triangular cost is $2^{60}$ and the cost at $1/10$ is 882. The theorem `approach` gives an explicit sequence tending to the triangular endpoint.

## Proof guide

The coefficient formula for the reflected triangle is proved in `PLGAInterpolation.triangular_entry`.

The Lean index $d$ gives width $w=d+2$. The Boolean $c$ selects row centering. $T$ is an arbitrary nonempty finite type, including a token word. Only the first map and the output read the label. The path is t times the symmetric tensor plus 1−t times the reflected upper triangle, projected in either case. The shared module SliceCore.IntegralSolution supplies the exact integer construction at t=1. The file Interpolation proves the prime criterion argument over characteristic zero.

For the triangular endpoint, fixing one transformed token and the all-zero feature word gives the converse. Integer row differences give the matching upper bound. In [`generic_det`](Proofs/Generic.lean#L83), the feature maps from Theorem C.1 give a polynomial output matrix whose determinant is one at the symmetric endpoint. Away from its roots, multiplying by the inverse corrects the output. For the quantitative estimate, truncation by the count of nonzero letters bounds the discarded Frobenius energy. The Euclidean operator norm of a site map is the square root of the largest eigenvalue of its input Gram matrix. See [Interpolation](Proofs/Interpolation.lean) for the modular proof.

## Expansion on the real path

The following argument concerns a **root limit**. The selected Lean calculations `polar_expansion` and `triangular_expansion` cover $t=1$ and $t=0$. The further theorems [`path_expansion` and `path_rate`](Proofs/RealPath.lean) cover the whole real line. They lie outside the 27 selected statements. Take $w=d+2\ge3$, $c=0$ or $1$ and $r=w(w+1)/2-c$. For $t\ne0,2$, diagonal coefficients are unchanged and each off-diagonal orientation has nonzero multiplier $t$ or $2-t$ relative to the symmetric form.

Choose a basis of a $k$-dimensional second-input subspace with identity on its $k$ pivot coordinates. First project onto the symmetric pivot block. Taking first inputs at pivots gives one independent vector per unordered pivot pair, including the diagonal. Taking first inputs outside the pivots gives zero projection there. Projection of these latter vectors to the mixed coordinates gives $k(w-k)$ distinct nonzero coordinate vectors up to scale. Right centering on symmetric outputs kills just the common constant matrix. The output span therefore exceeds or meets $kr/w$, since
$$
k(k+1)/2+k(w-k)-c-kr/w=(w-k)(k/2-c/w)\ge0
$$
for $k\ge1$. The full second space attains equality. At $t=0$, fixing the first coordinate at the initial index gives an injective slice, while the second-input line at that index has one-dimensional output span. Reversing both indices exchanges $0$ and $2$ and preserves centering. Hence the endpoint expansion is one. With a finite nonempty alphabet, `field_rate` gives $w^2/r$ away from the two triangular endpoints and $w$ there. Exceptional finite powers remain possible. The Lean proof counts kernel dimensions. It records the strict triangle of a pivot block and one extra scalar for centering. Row differences cancel the centering term. The pivot equations then recover the missing triangle and all remaining rows. At a triangular endpoint an injective slice and a single supported column give the two bounds. The [rational checks](examples/separation.py) illustrate the argument.
