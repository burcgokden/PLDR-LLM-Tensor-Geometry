# Minimal cyclic measurements for centered Gram responses

A mixed derivative measures the centered Gram response. A frame for an enumerated query matrix gives a decoder intervention when its rows refer to distinct, independently editable earlier slots and exclude the endpoint. Centered logits and all pairwise log odds determine one another. For nonempty finite probes, full rank on symmetric directions modulo the constant direction characterizes reversibility and preserves every feasible label budget. At width $d\ge3$ the cyclic moment construction needs exactly $\lfloor d/2\rfloor+1$ calls of $d$ coordinates. The decoder results establish open dense visibility for specified analytic families, including layouts with repeated symbols.

**Burc Gokden** · [Preprint v1](https://arxiv.org/abs/2612.25854v1) · [Theorem statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

## Layouts and implementation

At width $d\ge3$ the necessary count is $k\min(d,M-1,v-1)\ge d(d+1)/2-1$. Here $M$ is the model width, $v$ the vocabulary size and $k$ the number of calls. A dimension count alone supplies no construction. Use deterministic evaluation and form each prefix's query Gram afresh before masking scores. A longer sequence's Gram can change the earlier queries' effects.

- **Parameters.** Use the specified analytic routed family with valid sums, a nonempty metric stack, positive floors, scale and power base. For `networkResponse` check the [zero first metric output condition](#from-native-gram-changes-to-log-odds) at the evaluation parameter. The specified trainable and routed families satisfy it at every parameter.
- **Padding.** Write $h$ for the layout parameter called $\nu$ in the three routed layout theorems. They assume $h\ge2$. In [`routedCyclic`](Challenge.lean#L966) this means at least two padding positions. The conclusion is observability. The intervention frame size is a separate choice.
- **Rotations.** Distinct probes use orthogonal rotations. Reuse also needs the offset composition law and no eigenvalue $-1$ at gaps $1,\ldots,d$ for the cyclic layout or $1,\ldots,d-1$ for the anchor. The paper's condition through $d$ covers both.
- **Frames.** Supply observability and `OrderedCall` to [`routedFrames`](Challenge.lean#L950), with free query bias and distinct conjugate rotary nodes, including the fixed node $1$ at odd width. At maximal rank, a frame with $r\ge1$ columns exists exactly when the enumerated query matrix has $a\ge d+r$ rows. Lean writes $a\ge d+\nu$ here with $\nu=r$.
- **Decoder access.** For arbitrary row edits, the [ordered positions](#query-rows-and-decoder-slots) must be distinct earlier slots, each independently perturbable, and must exclude the endpoint.
- **Head count.** Require $d\mid M$ for an integer number of heads. The wide cyclic witness admits $M\ge d+1$, so $2d$ is the first multiple in that layout.

| Panel | Model width $M$ | Vocabulary $v$ | Calls |
| --- | --- | --- | --- |
| Distinct probes | at least $2d$ | at least $d+k+1$ | $\lfloor d/2\rfloor+1$ |
| Even reuse with anchor | $d$ | $d$ | $d/2+1$ |
| Odd cyclic reuse | $2d$ | $d+1$ | $(d+1)/2$ |
| Odd single-head anchor | $d$ | $d$ | $(d+3)/2$ |

At $d=63$ the full panel uses 32 calls while the single-head anchor needs 33. At $d=64$ even 32 full calls fall short by 31 dimensions. The [33-call example](#a-33-call-anchor-at-width-64) uses $h=r=2$. Generic rank gives no lower bound on the smallest singular value at a trained checkpoint.

The [pilot implementation](https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry/blob/423284acdc9763b8d3bf08ec21499f97377474fa/pilot/response.py#L65-L148) rotates queries and keys, packs heads and accumulates the whole-call Gram before masking scores. `r.total` prescribes the same sum, including any multiplicities, for the Gram, attention numerator and denominator in the active final head. The routing mask acts in earlier and parallel branches. A new prefix can change earlier rows through the Gram, so each prefix needs a fresh evaluation. Per-call QR preserves the right Gram. Comparing output vectors across calls requires common output coordinates. The witness uses shared selectors, zero padding embeddings and gated branches. The suffix has two normalizations followed by centered readout. `bW` enters after multiplication by `W`, before activation and powering. `ba` enters after multiplication by `a`. Tying sets these two biases to zero and uses the embedding table for readout. Untying leaves `bW`, `ba` and the readout matrix free. In both cases `raw` is a dot product without additive bias.

The response proof imports the shared [real recovery theorem](../Shared/RealCore/Square/AllPowers.lean). The Challenge imports only Mathlib.

For centered change $z$ over $v$ words, the sum of squared changes of all **ordered** log odds is $\sum_{ij}(z_i-z_j)^2=2v\|z\|^2$. Vocabulary RMS is $\|z\|/\sqrt v$. These norm conversions follow from centering. The selected `logOdds` theorem states the value identities.

The [two-layer regression](examples/observability.py) evaluates the same masked row at two prefix lengths. The whole-call Gram changes its output from 0.640457 to 0.760368. Reusing the earlier row shifts the next layer's mean by 0.039970. Freezing the Gram recovers the old row. This illustrates the mechanism in a simplified calculation, outside the trained model.

### Query rows and decoder slots

In one call let $p(i)$ be the slot looked up for row $0\le i<a$, let $e$ be the endpoint and let $Q$ be the $a\times d$ matrix of rotated queries at $p(i)$. [`networkFrames`](Solution.lean#L390) takes a row map as input. [`orderedFrames`](Solution.lean#L446) and [`routedFrames`](Solution.lean#L493) return an enumeration. The [`OrderedCall`](Proofs/Order.lean#L17-L20) predicate fixes the rotations at the enumerated rows and the endpoint and requires the call total to satisfy

$$
T(f)=\sum_{i=0}^{a-1} f(p(i))+f(e)
$$

for every slot function $f$. This permits repeated lookups, even a lookup of the endpoint. A [frame of size $r$](Proofs/Window.lean#L42-L50) consists of $r$ orthonormal columns in the left nullspace of $Q$. By rank–nullity the matrix criterion is $r\le a-\operatorname{rank}Q$. At maximal rank $\min(a,d)$ and for $r\ge1$, this is equivalent to $a\ge d+r$. The row bound suffices at every rank. At lower rank additional frames may exist.

**To implement the edits**, require $p$ to be injective on $0\le i<a$, with $p(i)\ne e$. The slots must be actual earlier occurrences whose rotated queries can be varied independently at the Gram input. Use the same enumeration as for $Q$. If two rows look up the same slot, a single edit must agree on those rows. Any lookup of the fixed endpoint must receive zero change.

**A periodic example.** At $d=3$ take a plane rotation with step $\omega=2\pi/7$. The nodes $1,e^{i\omega},e^{-i\omega}$ are distinct but $R_{k+7}=R_k$. Let $p(i)=i\bmod 7$ for 14 rows, give slot $j$ rotation $R_j$ and use a separate endpoint with rotation $R_{14}$. The total $2\sum_{j=0}^6 f(j)+f(e)$ obeys the rule above.

Setting the linear query projection to zero and the bias to $(1,0,1)$ gives two stacked copies of the matrix $A$ with rows $(\cos(j\omega),\sin(j\omega),1)$. Since $A^\top A=\operatorname{diag}(7/2,7/2,7)$, the left nullspace of $Q$ has dimension 11. The unit vector $(e_0-e_7)/\sqrt{2}$ calls for opposite edits to one slot. A consistent frame has two identical blocks $B$ with $A^\top B=0$ and $2B^\top B=I_r$. It can have at most $7-3=4$ columns. A five-column frame therefore passes the matrix test but cannot be realized by edits to these seven slots. This example concerns the ordering and rotation conditions alone.

**Concrete layouts.** Apply the total identity to the indicator of a slot $u$. Its value counts earlier lookups of $u$ plus one if $u=e$. In [`distinct`](Proofs/Distinct.lean#L13-L26), padding, keys and probes have disjoint tags. In [`repeatPanel`](Proofs/Repeated.lean#L12-L23), first and repeated occurrences have different Boolean tags, and padding slots have separate indices. Both sums count each included slot once. Thus any enumeration satisfying the identity is injective on the earlier range and excludes the endpoint. Equal token values can occur at distinct slots. The counting argument establishes distinctness. The implementation must still provide independent query access.

Let $b$ be the zero-based endpoint order in the [schedule](Proofs/ReuseSchedule.lean#L98-L111). The [earlier row count](Proofs/ReuseSchedule.lean#L37) omits the current endpoint.

| Layout | Leading padding slots | Keys | Earlier rows, untied | Earlier rows, tied |
| --- | --- | --- | --- | --- |
| Distinct or cyclic | $h$ | $d$ | $d+h$ | $d+h+b$ |
| Anchor | $h+1$ | $d-1$ | $d+h$ | $d+h+b$ |

In the smallest anchor's final call, [padding slot 0 is the endpoint](Proofs/Order.lean#L22-L25) and earlier padding starts at slot 1. Each layout has a call with $b=0$. At maximal rank the common frame sizes are therefore $1\le r\le h$. Choosing $r=2$ cannot satisfy the cyclic padding hypothesis if $h=1$. With $h=2$, the shortest call cannot support $r=3$ at maximal rank. The [finite examples](examples/observability.py) check the periodic example and the slot counts.

### A 33-call anchor at width 64

Take $d=M=v=64$, padding parameter $h=2$ and frame size $r=2$. Label 63 keys from 0 to 62 and reserve symbol 63 for padding. The anchor starts with $h+1=3$ copies of the padding symbol followed by each key once. This 66-slot base realizes `anchorLayout` with $q=63$. Use `anchorOrder` endpoints $j=0,\ldots,32$.

| Readout | Append to the base for call $j$ | Earlier rows | Positions |
| --- | --- | --- | --- |
| Untied | Just $j$ | 66 | 67 |
| Tied | The ordered sequence $0,\ldots,j$ | $66+j$ | $67+j$ |

The shortest call has $66=d+r$ earlier rows. The last tied call has 98 earlier rows and 99 positions including the endpoint. For example, key 0 and an endpoint carrying symbol 0 occupy different slots. Recompute the whole prefix for each call. Every occurrence contributes to the active head's Gram and attention sums before masking scores. The earlier and parallel routes retain the specified decoder parameters.

On rotary plane $\ell=0,\ldots,31$ choose frequency $2\pi(\ell+1)/131$. The 64 exponents $\pm1,\ldots,\pm32$ are distinct modulo 131. A root of odd order cannot yield $-1$ at any integer gap. Plane rotations compose by adding offsets. This supplies the adjacent reuse condition through gap 64. Use a free query bias, a nonempty metric stack, positive floors, scale and power base, with the first metric residual output matrix and bias fixed at zero for all parameters. In the tied case set $b_W=b_a=0$ and use the embedding readout. The untied construction permits a free readout and both biases. The final shift and exponents remain free.

Here $32\cdot63<2079=33\cdot63$. The [finite checks](examples/observability.py) verify the layout, capacity and nodes. This analytic family gives no bound on conditioning at a trained checkpoint.

## Hypotheses by result

| Result | What to supply |
| --- | --- |
| `mixedResponse` and `centeredResponse` | An orthonormal frame perpendicular to the earlier queries, differentiability nearby, continuity of the derivative at the base and the appropriate constant-shift invariance. |
| `reversible` and `exactResponse` | A nonempty finite probe type makes projected products span the visible space. The inverse under full rank is real and need not preserve a lattice. |
| `sameWireSizes` and `priceEquality` | Full rank transfers feasible budgets. For prices also require monotonicity in both directions. |
| `cyclicInjective`, `callMinimum` and `analyticTransfer` | Distinct interpolation nodes invert the cyclic windows. A nonzero limiting minor gives a finite witness before analytic transfer. |
| `networkResponse` | Check `Floors.valid`, `Allowed` and `Regular`. Require `((W θ).metric 0).out = 0` at the evaluation parameter $\theta$. |
| `trainableWeights` and `routedTraining` | Their specified constructions supply regularity, free weights and a zero first metric output matrix for every parameter. |
| `distinctOrder` and `repeatedOrder` | Verify the concrete schedule's rotation and summation identities, including the endpoint. |
| `routedFrames` | Use the ordered calls, observability, valid floors and sums, free query bias and distinct rotary nodes. Count enumerated rows. |
| Decoder interventions | Require an injective earlier slot map excluding the endpoint and independent edits of those rotated queries. |

## From the intervention to an observable decoder

1. Given the slot access above, fix the last query, keys, values, incoming residuals and other heads. For the earlier rotated queries choose $Q^\top U=0$ and $U^\top U=I_r$. Perturb by $U(sX+tY)$. The linear Gram change vanishes. Under the regularity and invariance hypotheses, [`mixedResponse`](Challenge.lean#L597) and [`centeredResponse`](Challenge.lean#L621) identify half the mixed derivative. For $S=\operatorname{sym}(X^\top Y)$ the visible representative $S-ESE$ equals $R+R^\top E$ with $R=S(I-E)$. Check [`reversible`](Challenge.lean#L630), [`sameWireSizes`](Challenge.lean#L640) and [`exactResponse`](Challenge.lean#L817) for the transfer of feasible budgets under full visible rank and the probe hypotheses.
2. Read [`cyclicInjective`](Challenge.lean#L605) and [`callMinimum`](Challenge.lean#L607) for the linear panel. The auxiliary `none` coordinate is zero on the visible space. At a decoder witness, [`analyticTransfer`](Challenge.lean#L609) first uses a nonzero minor of a limit to obtain a **finite** injective example, then analyticity gives an open dense set. This gives no bound on the smallest singular value.
3. Check `Floors.valid` and `Allowed` for the chosen panel. In the appropriate family [`trainableWeights`](Challenge.lean#L809) or [`routedTraining`](Challenge.lean#L942) supplies `free`, `Regular` and the zero first metric output required by [`networkResponse`](Challenge.lean#L775) at every parameter. For $h\ge2$, use [`routedDistinct`](Challenge.lean#L962), [`routedCyclic`](Challenge.lean#L966) or [`routedAnchor`](Challenge.lean#L970) with the corresponding layout and rotation hypotheses to obtain `Observable`.
4. Supply `OrderedCall` from [`distinctOrder`](Challenge.lean#L826) or [`repeatedOrder`](Challenge.lean#L823) **and** observability to [`routedFrames`](Challenge.lean#L950). The rotary nodes must be distinct, including node 1 for an unpaired coordinate. The free query bias is part of the parameterization. This gives a common open dense set of parameters for injectivity of the readout differential and maximal rank of every enumerated query matrix.

## Mathematical question

The dimension count alone does not exhibit an injective panel with a prescribed sparsity
pattern. The cyclic construction uses symmetry to couple independently centered rows. The
analytic result identifies exactly which type of limit suffices to transfer a finite linear
test to a family of response matrices.

Put $E=\mathbf{1}\mathbf{1}^\top/d$, $C=I-E$ and $k=\lfloor d/2\rfloor+1$.
A direction $L=L^\top$ is represented by unordered coordinate pairs.
The extra coordinate indexed by `none` is $(ELE)_{00}$. This scalar enforces
the constraint $ELE=0$ and does not count as a call. For each column $a$
the panel returns the moments

$$
\sum_{j=1}^k (LC)_{a+j,a}\, x_{a+j}^{p},
\qquad 0\le p<k ,
$$

with feature indices taken modulo $d$. Distinct nodes make each window
a Vandermonde system. Symmetry and overlap of the selected pairs force
the row means to agree, and the extra scalar eliminates the constant.
Injectivity of a linear array with only $kd+1$ rows requires
$kd\ge d(d+1)/2-1$. At width 64 the lower and upper bounds both give
**33 calls for this linear measurement problem**. In a decoder the last normalization and vocabulary centering further limit each call. At $M=v=d=64$, $33\cdot63=2079$ still suffices under the [layout and frame assumptions](#layouts-and-implementation). Form the Gram separately on each prefix before masking scores.

For a smooth Gram readout $f$ and an orthonormal frame $U$ perpendicular
to the columns of $Q$, substitute $Q+U(sX+tY)$. The mixed derivative
at zero applies $Df(Q^\top Q)$ to $X^\top Y+Y^\top X$. The theorem `centeredResponse` also includes the factor one half and the projection onto the symmetric quotient.

If $L_n A(\theta_n)$ tends to the cyclic matrix, its column Gram determinant
is eventually nonzero. This gives a full-column-rank witness for $A$.
The analytic identity theorem makes the nonzero determinant locus open
and dense. For the explicit cyclic decoder we prove genericity directly from a finite witness. The anchor lemma treats a zero-sum symmetric
matrix whose selected centered entries cover the anchor row and one
orientation of every other pair.

## From tokens to centered logits

[Embedding.lean](Proofs/Embedding.lean) constructs centered orthonormal columns for the $d$ key symbols and $k$ probes in model width $M\ge 2d$. The shared projections compensate for the positive normalization scales and any fixed orthogonal rotation at each active symbol. The remaining symbol has zero embedding. [Native.lean](Proofs/Native.lean) computes the query Gram, the scores, the attention weighted values, the residual, two suffix normalizations and centered vocabulary logits. The one-probe panel uses a bias mask. The prefix panel uses the exponent mask. Both use the embedding columns for readout. This is a permitted specialization when the output matrix is free.

The [score calculation](Proofs/Readout.lean) uses the positive mass of inactive tokens to rule out a common nonzero score variation when all centered logit derivatives vanish. It works at finite nonzero query scale. [Smooth.lean](Proofs/Smooth.lean) proves joint real analyticity for the embeddings, three shared projections and Gram perturbation. The [analytic argument](Proofs/AnalyticLogits.lean) then gives an open dense set of full rank parameters in this model. The binary metric mask, rotation matrices, normalization floors and residual scale are fixed. The vocabulary here consists of one padding symbol, $d$ keys and $k$ probes.

[Lift.lean](Proofs/Lift.lean) extends this conclusion to any larger analytic family with the stated forward realizations. Its hypothesis allows a different common shift at each call and intervention. The proof differentiates the forward identity after centering just the selected logits. It requires no assumption on the rank of the derivative.

[RotaryBias.lean](Proofs/RotaryBias.lean) constructs a real query bias with components $(1,0)$ on every adjacent pair and a final $1$ in odd dimension. Setting the linear projection to zero makes the earlier hidden states irrelevant. Combining each cosine and sine pair over the complex numbers gives the two geometric progressions at the corresponding rotary nodes. Distinct nodes imply maximal generic query rank for every fixed hidden matrix, even with repeated rows.

[Window.lean](Proofs/Window.lean) lets all the hidden rows depend analytically on the parameters. At a fixed row count, one open dense set works for every positive frame size. In the [concrete schedules](#query-rows-and-decoder-slots), adding the endpoint converts an earlier row count to the call length.

## From native Gram changes to log odds

For each call with [independent slot access](#query-rows-and-decoder-slots), hold the endpoint query, keys, values, incoming residuals and other heads fixed. Choose $U$ with $Q^\top U=0$ and $U^\top U=I_r$. For $Z=sX+tY$ with $X,Y$ of size $r\times d$, add row $i$ of $UZ$ to the rotated query at the corresponding earlier slot. Each call uses its own frame and the same $Z$. The change to the whole Gram is

$$
(Q+UZ)^\top(Q+UZ)-Q^\top Q=Z^\top Z.
$$

The cross term is $X^\top Y+Y^\top X$. The first variation vanishes. Under the differentiability, continuity and constant-direction invariance hypotheses, half the mixed derivative gives $J\Pi(X^\top Y)$. A token substitution or shared weight change can also alter other paths.

[`networkResponse`](Solution.lean#L360) fixes $\theta$ and evaluates the response to the additive Gram input $Z^\top Z$ at $s=t=0$. Check `((W θ).metric 0).out = 0` at this $\theta$. [`trainableWeights`](Solution.lean#L408) and [`routedTraining`](Solution.lean#L481) prove this for every parameter in their respective families, tied or untied. In a different analytic family a zero matrix at a rank witness alone is insufficient.

To see why, the [first metric residual layer](Proofs/Network.lean#L60-L69) forms $x+O_0(\theta)g_\theta(x)+b_0(\theta)$ before normalization. If $O_0(\theta)=0$, [row centering](Proofs/NetworkResponse.lean#L18-L58) removes the constant shift from adding a multiple of $E$ to the Gram. A fixed bias does not affect this argument. A branch contribution $\lambda x_1 e_1$ vanishes at $\lambda=0$, yet a shift $c\mathbf1$ leaves the centered difference $\lambda c(e_1-\mathbf1/d)$ at other parameters. This illustrates why the proof checks the output matrix at the evaluation point.

With $S=\mathrm{sym}(A)$, $R=SC$ and $E=I-C$, the projection $\Pi A=S-ESE$ equals $R+R^\top E$ and $(\Pi A)C=R$. This change preserves rank but can change lengths. For $r>0$, single-row probes span the visible space. A rank drop prevents reversal by output flattening. Full rank supplies a left inverse, transfers feasible budgets and monotone prices, and yields the exact centered label threshold.

For logits $x$ and softmax probabilities $p$, `logOdds` proves $C_v\log p=C_v x$ and $\log(p_i/p_j)=(C_vx)_i-(C_vx)_j$. Averaging over $j$ recovers coordinate $i$. The partition term cancels, so the identities transfer to derivatives wherever defined. The proofs use Euclidean centered logits. Vocabulary RMS includes a factor $1/\sqrt v$.

## Scope and mathematical sources

Theorem 4.1 is formalized through full-rank reversibility, ordinary monotone prices and equality of all feasible auxiliary dimensions. The full-rank numerical ceiling follows at every tensor power from the included recovery theorem. For Theorems 4.2 and 4.3, the trainable network results above prove generic rank and the necessary dimension bound using the free weights and analytic branches. The adjacent-plane calculation checks the rotation hypotheses and the window criterion using the frequency assumptions in Theorem 4.3.

The constant-shift hypothesis in [Differential.lean](Proofs/Differential.lean) is the invariance of the stacked readout along the averaging matrix. The paper's initial row centering implies this invariance. [Reversal.lean](Proofs/Reversal.lean) allows arbitrary linear substitutions on both inputs and the output in the converse. [Wire.lean](Proofs/Wire.lean) uses the tensor product of the output spaces and indexes both full inputs by words. Input two has a single matrix for every auxiliary label.

The [metric stack](Proofs/Metric.lean) has disabled residual branches, unit gains and strictly positive floors. Its interaction uses the paper's bias mask with exponent one or its binary exponent mask with final shift one. [Limit.lean](Proofs/Limit.lean) computes the rescaled score-row limit. [Witness.lean](Proofs/Witness.lean) and [AnchorWitness.lean](Proofs/AnchorWitness.lean) give eventual injectivity of both augmented arrays. The extra row is the quotient constraint. [Postprocess.lean](Proofs/Postprocess.lean) requires a convergent, injective limiting postprocessing map and an eventual factorization. [Rotary.lean](Proofs/Rotary.lean) uses a nonzero column scale at each distinct node. [Frame.lean](Proofs/Frame.lean) constructs a frame of size $r$ for every query matrix with at least $d+r$ rows.

The mathematical source is Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1), Theorems 4.1, 4.2 and 4.3, selected differential, measurement and dimension arguments.
The query-dependent setting is described in [Gokden,
PLDR-LLM](https://arxiv.org/abs/2410.16703v1) and in volume I of the monograph cited in the
preprint’s Table 1.2. The analysis uses the standard Vandermonde determinant and analytic
identity theorem. The cyclic support and quotient constraint specify the recovery problem.

The earlier Response and Panel modules establish Gram expansion, a general quadratic
derivative, Vandermonde window inversion, the cyclic kernel argument and an extremal lemma
for anchored means.
The new proofs differentiate the actual Gram perturbation, define the augmented measurement
matrix, derive a call bound for arbitrary linear measurements, prove analytic transfer from
a convergent sequence of left transforms, and complete the orientation and anchor argument.

The [original Lean release](https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry/tree/423284acdc9763b8d3bf08ec21499f97377474fa) is pinned for attribution. All substantive Lean code for this entry is in this repository. The project builds independently of that release.

[Return to the project and proof index](README.md)
