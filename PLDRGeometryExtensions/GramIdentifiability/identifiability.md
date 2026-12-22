# Identifiability of normalized Gram matrices at fixed query length

Consider Gram matrices of real query arrays, normalized row by row with common gains, shifts and a positive floor. With at most one vanishing gain, equality of observations is equivalent to a single constant offset across all Gram entries. Equivalently, the squared pair distances and the centered diagonal coincide. At fixed length a Gram is uniquely determined exactly when the centered query matrix has full row rank. Length-one tests detect the exact gain threshold, and every query of length at least the feature dimension admits a collision. A Moore-Penrose formula parametrizes every compatible Gram at the prescribed length.

**Burc Gokden** · [Preprint v1](https://arxiv.org/abs/2612.25854v1) · [Theorem statements](Challenge.lean) · [Lean proofs](Proofs/Fiber.lean) · [Formalization metadata](formalization.yaml)

Start with [`gainThreshold`](Challenge.lean#L76) for the universal limit on missing gains. Then [`fixedLength`](Challenge.lean#L60) ties uniqueness at the given length to full row rank of the centered queries. Finally [`compatibleGrams`](Challenge.lean#L113) constructs the full fiber. These are statements about the Gram. Query factors retain left-isometry freedom.

For a realizable observation at length $s$, let $C$ center the features, $X=QC$, $B=Q^\top QC$ and $K=CB$. The compatible Grams are $BK^\dagger B^\top+t\mathbf1\mathbf1^\top$ for $t\ge0$, with $t=0$ forced if $X$ has rank $s$. A spare orthogonal direction realizes every allowed offset by adding the same vector of length $\sqrt t$ to each canonical column. The factor can still rotate. Two missing gains hide the difference between zero and $e_i-e_j$ on one row. The `residualInput` collision allows zero output gain and leaves fixed trained suffixes to separate analysis.

## Mathematical question

Row normalization can hide a constant independently in each row. Gram symmetry couples
those freedoms, and the length of the query limits which remaining offsets can occur. The
gain threshold and the full-row-rank criterion separate two distinct causes of information
loss in attention models.

Let $Q$ be a real $s\times d$ array, $D=Q^\top Q$ and
$C=I-\mathbf{1}\mathbf{1}^\top/d$. For each row $x$ of $D$, write $z=xC$.
The observed row has entries

$$
\gamma_i z_i/\sqrt{\|z\|^2/d+\varepsilon}+\beta_i .
$$

The two observations use the same $\varepsilon>0$, gains and shifts.
A centered vector has zero sum, which recovers one missing normalized
coordinate. The positive floor makes the radial operation injective.
Equality therefore leaves row constants, and symmetry makes them a
single scalar. The alternative geometric description uses
$D_{ii}+D_{jj}-2D_{ij}$ together with the diagonal after subtracting its mean.

At fixed $s$, full row rank of $QC$ gives a right inverse and forces a
square isometry between factors. When rank is deficient, opposite
translations expose a nonzero offset. Since $C\mathbf{1}=0$, full row
rank is impossible when $s\ge d$. With two zero gains, a single query
row supported on the missing coordinates changes a squared distance
from zero to four without changing the observation.

### The floor in `missingPair`

Theorem 3.1 assumes $\varepsilon>0$. The Lean statement [`missingPair`](Challenge.lean#L68)
allows every real $\varepsilon$. At width two, zero squared distance forces $q_1=q_2$,
so every Gram row is constant. After centering, the radicand is $\varepsilon$. At zero
the quotient is undefined, and for a negative floor there is no real square root.
Lean assigns zero to the square root of any nonpositive radicand and to division by zero.
The normalized row then equals $\beta$. This convention is unnecessary for the paper's
positive floor.

## Where the compatible ray begins

Let $C$ remove the mean, $X=QC$, $D=Q^\top Q$, $B=DC$ and $K=CB=X^\top X$. At the given length $s$ the full fiber is
$$
D_*+t\mathbf1\mathbf1^\top,\qquad D_*=BK^\dagger B^\top,\qquad
t\ge0,\qquad \operatorname{rank} X=s\implies t=0.
$$
Projection of the query columns onto the range of $X$ gives $D_*$. The identical remainders have common squared norm $t$. A spare orthogonal direction realizes every nonnegative $t$. Starting at the observed Gram can miss smaller completions. A nonzero constant row and the zero row both give $D_*=0$. At $s\ge d$ a spare direction always exists.

The criterion concerns the Gram. A factor may still change by a left isometry. If gains $i,j$ both vanish, the zero row and $e_i-e_j$ have identical observations for the same shifts and floor, despite squared distances zero and four. This rules out a universal guarantee. The zero-final-gain collision is an existence example. No inversion of arbitrary noisy observations is assumed. See [Riechers on LayerNorm geometry](https://arxiv.org/abs/2405.04134) and [Albert on pseudoinverse criteria](https://doi.org/10.1137/0117041). The gain threshold and fixed-length fiber motivate the companion stability problem.

## Scope and mathematical sources

Theorem 3.1 and Corollary 3.3 hold for the dimensions in the paper. The proof permits arbitrary nonempty finite feature sets for the fiber and fixed-length results. The residual statement uses a nontrivial feature set. Subsequent row operations are arbitrary fixed functions. The downstream collision uses zero gains in the final normalization. Identification concerns the Gram, with no uniqueness claim for a factor.

Write $B=DC$ and $K=CB$. The proof constructs a symmetric $G$ satisfying all four Moore-Penrose equations for $K$. The compatible Grams are precisely
$BGB^\top+t\mathbf{1}\mathbf{1}^\top$ with $t\ge 0$ and $t=0$ if $QC$ has full row rank.
The existence direction translates the centered query in an orthogonal direction of prescribed norm when the rank is deficient. The construction uses the spectral theorem and works also for $K=0$.

The mathematical source is Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1), Theorem 3.1 and Corollary 3.3 in §3.
The preprint’s Table 1.2 credits the geometry of row normalization to
[Riechers](https://arxiv.org/abs/2405.04134v1) and a centered inverse to [Karbevski and
Mijoski, Lemma C.1](https://openreview.net/pdf?id=MymWOsYUAC). The PLDR setting is
described in [Gokden, §2.1](https://arxiv.org/abs/2410.16703v1). The Gram constraint and
the fixed row count lead to the two identifiability criteria here.

The radial inverse argument, Gram symmetry, missing-gain example and fixed-length
translation proof are adapted from the Lean 4.19 Gram, Examples and FixedLength
developments.
The new equivalence characterizes admissible gains by universal tests at length one. A
further theorem produces a same-length collision for every query with at least as many rows
as columns.

The [original Lean release](https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry/tree/423284acdc9763b8d3bf08ec21499f97377474fa) is pinned for attribution. All substantive Lean code for this entry is in this repository. The project builds independently of that release.

[Return to the project and proof index](README.md)
