# Exact integer recovery of polarized Gram tensors at every tensor power

For width w ≥ 3, a nonempty finite token set and N ≥ 1, integer site maps recover the ordered product XᵀY from its ordinary or right-centered Gram polarization. The minimum label count is ⌈w^(2N)/r^N⌉, with r = w(w+1)/2 minus one for centering. The second input can stay unchanged at every power, including zero. A single integral construction on extracted slices works over every commutative ring with identity.

**Burc Gokden** · [Preprint v1](https://arxiv.org/abs/2612.25854v1) · [Theorem statements](Challenge.lean) · [Lean proofs](../Shared/SliceCore/IntegralSolution.lean) · [Formalization metadata](formalization.yaml)

[`integerAllPowers`](../Shared/SliceCore/IntegralSolution.lean#L266) gives two equivalences. Site maps act on rational coefficients. After extraction, the second map is the identity and one choice of the remaining integer maps works over every commutative ring. The threshold concerns this common construction. The fixed test must have full rank at every prime. Choosing unrelated tests at different primes would leave the integral argument incomplete.

## The threshold

Write $w=d+2\ge 3$ for the width and let $c$ be zero in the ordinary case and one in the centered case. Set

$$
r=\frac{w(w+1)}2-c,\qquad M_N=\left\lceil \frac{w^{2N}}{r^N}\right\rceil .
$$

The source is the coefficient tensor of $(X^\top Y+Y^\top X)P/2$ over the rationals, where $P$ is the identity or the mean-centering projector. The target is the coefficient tensor of $X^\top Y$. The local matrices have integer entries. A shared label is available to input one and the output. Input two uses one common matrix. The token type can be any nonempty finite type, including words of $N$ tokens. The lower bound allows arbitrary token mixing.

Let $m_N$ be the minimum label count. For all the parameters above,

$$
m_N=M_N.
$$

For example, at width 64 and power five either form needs 30 labels, whereas repetition gives 32. The construction yields integer preimages after extraction. Mapping these coefficients to any commutative ring preserves the identities, even in characteristic two.

The final theorem [`integerAllPowers`](../Shared/SliceCore/IntegralSolution.lean#L266) covers the original tensor with integer site matrices and the extracted integral presentation. The proof uses a separate ten-label construction at centered width four and power four.

### Identity at the second input

[Fixed second input](Proofs/FixedSecond.lean#L20) works directly on the original rational coefficients $S$. It chooses integral feature maps $A'_j,L'_j$ before the finite token type $T$, with the identity on input two and $I_T\otimes A'_j$ on input one. The equation recovers the ordered product as a bilinear map. A single observed symmetric value need not determine an ordered matrix.

For $m\ge M_N$, write $F=(U\otimes U)S M$ for the extracted coefficients. Use the integral solution $\sum_j(A_j\otimes I)F L_j=I$ over the rationals, including the one-label identity at $N=0$. Set
$$
K=I\otimes U,\qquad D=\sum_j(A_jU\otimes I)S(ML_j).
$$
Then $KD=I$. The matrices are square over the rationals, so $DK=I$. Take $A'_j=A_jU$ and $L'_j=ML_jK$. These are integral. Insert matching token indices to obtain the same identity for every finite $T$, even the empty type. Conversely, a singleton token type forces $mr^N\ge w^{2N}$ by the rank of the target block.

### How the last case closes the argument

Read [`windowThreshold`](Challenge.lean#L466), [`exactExceptFourth`](Challenge.lean#L475) and [`allPowersIffFourth`](Challenge.lean#L483) in sequence. The remaining centered case at $w=N=4$ has $9\cdot9^4=59049<65536\le10\cdot9^4=65610$. The [ten-label construction](#the-ten-label-construction) supplies [`centeredFourTen`](Challenge.lean#L491), closing [`integerAllPowers`](Challenge.lean#L497) for positive powers. The packed $1024\times1098$ integer residual has a right inverse, checked in sixteen groups. A nonzero minor modulo two would suffice over the reals, but an odd determinant need not be an integer unit. The [manuscript’s signed-minor computations](../../integer_blocks.py) furnish separate evidence. Extract the integral presentation before reducing at primes dividing $2w$.

## Which coefficients change rings

In `integerAllPowers`, `SiteRecovery` acts on the **rational** array with integer site matrices. `IntegralRecovery` first extracts integer slices $S_N$. It supplies a single choice of integer maps $A_j,L_j$ such that $\sum_j(A_j\otimes I)S_NL_j=I$ after base change to **every** commutative ring with identity. Extraction precedes reduction, so a prime dividing $2w$ causes no division in the residue field. The Lean width parameter is $w-2$.

For one fixed test matrix, full rank at every prime makes the ideal of maximal minors the unit ideal. Unrelated tests at individual primes would leave this step open. The last case of `allPowersIffFourth` is `centeredFourTen`. At width and power four the $1024\times1098$ residual system splits integrally. Its independent product check has absolute entry bound $20\cdot3748=74960$. Binary full rank would establish characteristic-zero rank alone. This arithmetic construction also supports the companion recovery, distortion and rate proofs.

## How the proof works

1. [Polarization](../Shared/SliceCore/Polar.lean) and [extraction](../Shared/SliceCore/Source.lean) identify the unordered-pair basis. The centered form drops the single diagonal pair $(0,0)$. A shear and its integer inverse allow simultaneous tests for all retained basis vectors. The converse factorization bounds the output dimension by $r^N$.
2. [Rectangular systems](../Shared/SliceCore/Maps.lean) use $m$ labels and generate arbitrary integer arrays with $q$ rows and $w$ columns. The intermediate index in a composition occurs entirely inside the first site matrix. [The dual test](../Shared/SliceCore/Dual.lean) works in every abelian group, so it detects torsion in the cokernel.
3. [Pairs](../Shared/SliceCore/Pair.lean) give $2\to w+1$ in the ordinary case. [Triples](../Shared/SliceCore/Triple.lean) give $3\to3(k+1)$ for $w=2k+1$. The [path argument](../Shared/SliceCore/Path.lean) uses an invertible commutator and an anti-diagonal recurrence. The [even variant](../Shared/SliceCore/Even.lean) adds a terminal coordinate.
4. [Packing](../Shared/SliceCore/Pack.lean) lets several pairs share one free row. In the odd centered case [three free coordinates](../Shared/SliceCore/Spare.lean) suffice at the first edge of a path. [Combining pairs and a triple](../Shared/SliceCore/OddCentered.lean) gives a full group of $w$ labels with $r$ output rows.
5. The [basic recurrence](../Shared/SliceCore/Growth.lean) maps $m$ to $g(m)$ rows. It satisfies $w g(m)+r\ge mr+w$. [Iteration](../Shared/SliceCore/Gap.lean) gives $w^N(g^{\circ N}(m)-1)\ge r^N(m-1)$. Thus $M_N+1$ labels always suffice. The [sharper test](../Shared/SliceCore/Width.lean) also tries splitting off a triple. If $M_N\ge2$ and $N$ steps from $M_N$ reach at least $w^N$ rows, the lower bound is attained. Lean checks only the size arithmetic for the width-64 specialization. All matrix constructions are proved symbolically.
6. [Site maps](../Shared/SliceCore/Sites.lean) and [preimages](../Shared/SliceCore/Recover.lean) link the two matrix problems with the full token contraction. The [local criterion](../Shared/SliceCore/LocalGlobal.lean) uses the ideal of integers $a$ for which $MX=aI$ is solvable over the integers. Lifting a right inverse modulo a prime and taking an adjugate produces a member of the ideal coprime to that prime. The same $M$ must work before choosing the prime.

## From local choices to one integral solution

[The pencil criterion](../Shared/SliceCore/Pencil.lean) is a sufficient condition for an exact construction. For two matrices $A,B$ in the linear system with $n$ rows, let $H_l$ send $l$ input vectors to the $l+1$ coefficients of their product with $A+tB$. Choose integer matrices $Y,F$ with $\det(BY)\ne0$ and $\det(H_l F)\ne0$. At every prime dividing $n!\det(BY)$ require a surjective system modulo that prime. Its coefficients may vary with the prime.

First use the Chinese remainder theorem to change $A$ to agree with these local choices and preserve the nonzero convolution determinant modulo an auxiliary prime. Outside the divisors of the new determinant, evaluation of the coefficient identity gives surjectivity for every shift. At its remaining prime divisors either the zero shift works by construction or $p>n$ and $B$ has a right inverse. In the latter case a degree-$n$ characteristic polynomial excludes at most $n$ shifts. A second application of the Chinese remainder theorem chooses one integer shift, and the local criterion gives an integral right inverse.

The square sieve below supplies the necessary local and characteristic-zero results beyond the explicit ranges.

## Reusing the kernel

A rectangular map can leave unused integer directions in its kernel. [Carry.lean](../Shared/SliceCore/Carry.lean) and [Active.lean](../Shared/SliceCore/Active.lean) record when these directions can supply an additional row in the next tensor factor, independently of all rows already prescribed. The [transfer lemma](../Shared/SliceCore/Transfer.lean) reads a second pair of shift maps on two such kernel elements. The first input performs the composition internally. The label count does not increase.

For centered width three, a group of four labels gives six rows and leaves two independent reversed diagonals. Each additional triple gives five more rows. Starting with $4+3a$ labels yields $6+5a$ rows and one additional row at the following step. The [recurrence](../Shared/SliceCore/Advance.lean) records that deferred row. For example, six labels give $6\to10\to16\to27$, and nineteen give $19\to31\to52\to87\to146\to243$. The [direct proofs](../Shared/SliceCore/Exceptional.lean) avoid computing the maximal minors of the large slice matrices.

| Additional sharp cases | Proof |
| --- | --- |
| Centered width 3, powers 1 through 11 | [Kernel of two pairs](../Shared/SliceCore/KernelThree.lean) and [iteration](../Shared/SliceCore/Advance.lean) |
| Ordinary width 6, powers 1 through 41 | [Two kernel elements of the triple](../Shared/SliceCore/Six.lean) for the square, then the arithmetic test for the other powers |
| Centered width 4, powers 3 and 5 | [Two free anti-diagonals](../Shared/SliceCore/Four.lean) |

[Specific.lean](../Shared/SliceCore/Specific.lean) combines these constructions with the output bound. The paper uses explicit determinant calculations at ordinary widths five and six for the square, centered width three at powers three and five, and centered width four at power four. The first four of these cases follow here from the odd-width theorem and the kernel arguments. The ten-label construction below proves the fifth.

## Further exact cases

[Wide.lean](../Shared/SliceCore/Wide.lean) proves that $w\ge N2^N$ forces $M_N=2^N$ by bounding the gap between consecutive powers. This reduces each fixed power to finitely many widths. The first three powers attain the exact minimum at every width for both forms.

The four additional centered cube constructions work over the integers.

- At width 7, [SevenCube.lean](../Shared/SliceCore/SevenCube.lean) uses two intermediate labels and one free scalar to get 89 rows in the first two factors. The third reaches 343.
- At widths 16 and 18, [Seven.lean](../Shared/SliceCore/Seven.lean) and [SevenData.lean](../Shared/SliceCore/SevenData.lean) correct the three deleted corners and four boundary entries using seven integral kernel elements. The resulting seven-label maps give 59 and 66 rows respectively.
- At width 19, [Nineteen.lean](../Shared/SliceCore/Nineteen.lean) uses twelve homogeneous solutions to supply four extra rows, giving 690 in two factors. [NineteenCheck.lean](../Shared/SliceCore/NineteenCheck.lean) proves the elimination argument over arbitrary abelian groups. Lean checks the finite [table](../Shared/SliceCore/NineteenData.lean) by kernel reduction.

[RelayPair.lean](../Shared/SliceCore/RelayPair.lean) gives a two-factor transfer at every centered width $w\ge4$. [Regions.lean](../Shared/SliceCore/Regions.lean) uses it whenever setting aside a shift pair leaves the ordinary row count of the step unchanged. At width five, six labels give $16$ rows and a deferred row, then $45$ rows and finally $126\ge125$. The definition `exactRange` collects the arithmetic conditions used in this project.

[FiniteTest.lean](../Shared/SliceCore/FiniteTest.lean) permits a finite certificate for a fixed family with system matrix $M$. Supply an integral matrix $B$ with $\det(MB)\ne0$ and test only the primes dividing this determinant. At all other primes the compressed system is invertible. This reduces verification for a proposed family, leaving its construction as a separate problem.

## Dimension estimates over a field

[RestrictedImage.lean](../Shared/SliceCore/RestrictedImage.lean) proves two steps of the rectangular sieve for every power $N$. Write $n=w^N$, $R=r^N$ and $t=w(w-2c)/(w(w+1)-2c)$, where $c$ is 0 or 1. For an arbitrary $u$-dimensional subspace $W$, the dimension of the box slices with image in $W$ is at most $R((1-t)u/n+t(u/n)^2)$.

The proof orders the first-letter blocks by the sum of their indices, breaking ties by the first index. In the successive kernels the columns of a block lie in two subspaces at once, since swapping the indices gives the same block. Induction bounds the contribution by the smaller of their dimensions. The scalar inequality in `coupled` and the diagonal count in `count_twice` sum the estimates and account for the missing corner.

Given a linear map $Z$ with $q$ output coordinates and rank $z$, the map `push` sends the box coefficients of $F$ to the columns of $ZF$. If $lR\ge(q+4)n$ and $qt\ge n$, then $l$ times its rank is at least $z(q+n-z)+4z$. [Rectangular.lean](../Shared/SliceCore/Rectangular.lean) uses this estimate to count failures over a field of size $p$. Factoring a rank-$z$ test through a $z$-space and counting changes of basis bounds the number of such tests by $4p^{z(q+n-z)}$. Summing the resulting geometric series bounds the probability of failure by $4/(p^4-1)$. The proof recovers the matrix action by duality.

For each prescribed finite set of primes the Chinese remainder theorem gives an integral tuple that works at all of them. Including 2 also yields a nonzero compressed determinant over the integers. The tuple may depend on the finite set. The following argument gives one choice for every prime under the two rectangular inequalities.

[Incidence.lean](../Shared/SliceCore/Incidence.lean) works over an algebraically closed field of characteristic zero with algebraically independent coordinates. A rank-$z$ test needs at most $z(q+n-z)$ generators. Its linear constraints save at least $z(q+n-z)+4z$ coordinates. Even after adjoining the parameter of the line, this contradicts algebraic independence for any nonzero test.

[Descent.lean](../Shared/SliceCore/Descent.lean) considers possible initial vectors in left annihilators of successive convolution matrices. A nonzero stabilized subspace would give an eigenvector and a bad point of the line. This yields a finite convolution test. [Specialize.lean](../Shared/SliceCore/Specialize.lean) turns its determinant into a nonzero polynomial and specializes at integer arguments. The pencil criterion then supplies one integer tuple with an integer right inverse.

[EightFourth.lean](../Shared/SliceCore/EightFourth.lean) proves the tighter first stage at ordinary width 8 and power 4. An excess of at least 12 at each nonzero rank suffices for the 512 strata. The first three factors reach 911 rows and the last factor reaches the required 4096. [Windows.lean](../Shared/SliceCore/Windows.lean) proves the two-block criterion and checks the finite ranges by kernel reduction. The intermediate rows are internal to the first input map.

## The large-power argument

The [arithmetic reduction](../Shared/SliceCore/Square/IntegerRecoveryTarget.lean) isolates the square criterion of Appendix C. It proves strict surplus at the ceiling. For a nonzero test $Z$ it treats the case of a zero kernel separately. For a positive-dimensional kernel it groups the tests by test rank, kernel dimension, maximal slice rank and maximal joint rank.

* [Joint images](../Shared/SliceCore/Square/JointKernel.lean) and [two restriction inequalities](../Shared/SliceCore/Square/JointCount.lean) control the kernel dimension by the growth of the joint image. [Low-rank records](../Shared/SliceCore/Square/LowRank.lean) bound the number of small-rank slices and their field parameters.
* [Parameter selection](../Shared/SliceCore/Square/Parameters.lean) and the [exponent estimates](../Shared/SliceCore/Square/Budget.lean) exclude all bad points of a generic line in characteristic zero.
* [Grid multiplicities](../Shared/SliceCore/Square/Grid.lean) and the [rank estimate](../Shared/SliceCore/Square/RankGrid.lean) bound the average deficiency of a linear matrix on a finite grid. [Scalar extension](../Shared/SliceCore/Square/Change.lean) preserves the kernel dimension. [Grouping six samples](../Shared/SliceCore/Square/Grouped.lean) proves that at least half the tuples attain the required rank, including over the field of two elements.
* [Double counting](../Shared/SliceCore/Square/FinitePairs.lean) bounds the number of bad pairs in each class. The [final proof](../Shared/SliceCore/Square/FiniteRemainder.lean) combines the estimates with the integral specialization and the smaller constructions. This reduces the theorem to the centered fourth power at width four.

## The ten-label construction

For $w=4$, $r=9$ and $N=4$ the ceiling is $\lceil 65536/6561\rceil=10$. The [composition rules](../Shared/SliceCore/Fourth/Circuit.lean) keep track of output rows that are already prescribed and additional rows that can be varied independently. The [two-label maps](../Shared/SliceCore/Fourth/Channels.lean) leave two anti-diagonal kernel directions. The [four stages](../Shared/SliceCore/Fourth/Stages.lean) give 50 rows after two factors, 112 after three and 252 after four. Four further rows require $4\cdot 4^4=1024$ scalar entries.

The [coefficient formula](../Shared/SliceCore/Fourth/Formula.lean) maps $162+648+288=1098$ integer parameters to these entries while preserving the 252 rows. The [table](../Shared/SliceCore/Fourth/Table.lean) contains the coefficients and an integral right inverse. A [packing lemma](../Shared/SliceCore/Fourth/Packing.lean) justifies checking all columns of each row together with bounded integer arithmetic. Lean [checks every row](../Shared/SliceCore/Fourth/Proof.lean) in sixteen groups by kernel reduction. This construction is independent of the determinant files in the preprint.

## Mathematical sources

Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1), Theorem C.1. The proof here uses the extraction and the shift construction from the preprint. Its rectangular argument and uniform additive bound follow a different route. For background on rectangular blow-ups see [Derksen and Makam, Definition 1.5](https://arxiv.org/abs/1606.06701).

The [original Lean release](https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry/tree/423284acdc9763b8d3bf08ec21499f97377474fa) is pinned for attribution. All substantive Lean code for this entry is in this repository. The project builds independently of that release.

The example script checks the ten-label inequalities, an accumulator bound and a gcd identity. The kernel proof verifies the residual product in sixteen batches. The separate signed-minor argument retains its table hypothesis.

## Two checks on the construction

At centered width four and power four the [fourth-power construction](../Shared/SliceCore/Fourth/) reduces to an integral right inverse for a $1024\times1098$ residual. Full rank modulo two alone would leave possible odd divisors. For [the identity on input two](Proofs/FixedSecond.lean), the square identity $KD=I$ over the rationals gives $DK=I$. Only the original integral factor must be moved to the output.

## Why the order of choices matters

`fixedSecond` chooses the integral feature maps **before** the finite token type, leaves the second input unchanged and covers power zero. For a converse uniform over token types it suffices to take a singleton. An empty token type alone cannot detect the rank of a diagonal token block. A splitting over the integers gives an identity after base change to any commutative ring. The original averaging and centering formulas still involve denominators.

At centered width three and power two a label carries at most $5^2$ of the $3^4$ required directions. Three labels fall short and four suffice. With two labels and $a=b=1$, the [distortion estimates](distortion.md) give zero from the determinant bound and $31/324$ from the grid. These two estimates concern the same budgets.

[Return to the project and proof index](README.md)
