# Minimal cyclic measurements for centered Gram responses

At width d ≥ 3, cyclic moments attain the minimum floor(d/2)+1 calls with d coordinates each. Specified trainable analytic decoders realize visibility on an open dense parameter set under layout, rotation and frame hypotheses. Orthogonal changes to earlier queries reveal the centered Gram response through a mixed derivative. With nonempty probes, full rank on the symmetric quotient characterizes reversibility and preserves every feasible label count.

**Burc Gokden** · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Selection](comparator.json) · [Metadata](formalization.yaml) · [Local checks](../README.md#local-checks)

For an actual decoder first check $k\min(d,M-1,v-1)\ge d(d+1)/2-1$ and the [sufficient layouts](observability.md#layouts-and-implementation). They specify the trainable parameters, rotations, frames and readout. At model width and vocabulary 64 the 33-call anchor uses 67 positions per untied call or 99 through the final tied endpoint with two probe rows. Recompute the full prefix before score masking. Generic rank gives no bound on conditioning at a trained checkpoint.

## What to check

The cyclic moment result gives an exact call count in its measurement model. The decoder theorems transport visibility through specified analytic families. Their trainability, routing, bias and positional hypotheses matter. They imply no guarantee for a particular trained network. The response bridge imports real tensor recovery from the shared package.

Use the [decoder proof map](observability.md#from-the-intervention-to-an-observable-decoder) to track the panel, trainability, genericity and simultaneous frame hypotheses.

## Mathematical guides

- [Minimal cyclic measurements for centered Gram responses](observability.md) · [Examples](examples/observability.py)

## Scope of the selected results

The routed decoder requires an analytic trainable family, valid call sums, positive floors and power base, and the stated layout and rotation conditions. Ordered positions and free query bias enter the frame construction. Open density gives no conditioning estimate.

Hold the final query, keys, values, residual inputs and other heads fixed. For $Q^\top U=0$ and $U^\top U=I$, vary earlier rotated queries by $U(sX+tY)$. The first variation vanishes and half the mixed derivative gives $J\Pi(X^\top Y)$. For $S=\operatorname{sym}(X^\top Y)$ and $E=\mathbf1\mathbf1^\top/w$, the representative $R=S(I-E)$ determines $\Pi=S-ESE=R+R^\top E$. The two coordinates can have different norms. With nonempty probes, full visible rank supplies a real left inverse. It gives no integral guarantee.

For $w\ge3$, $\nu\ge2$, a nonempty metric stack and model width $M$ divisible by $w$, the necessary count is $k\min(w,M-1,v-1)\ge w(w+1)/2-1$. The [four constructions](observability.md) give these sufficient choices.

| Layout | Model width $M$ | Vocabulary $v$ | Calls $k$ |
| --- | --- | --- | --- |
| Distinct probes | $\ge2w$ | $\ge w+k+1$ | $\lfloor w/2\rfloor+1$ |
| Even anchor | $w$ | $w$ | $w/2+1$ |
| Odd cyclic reuse | $2w$ | $w+1$ | $(w+1)/2$ |
| Odd single-head anchor | $w$ | $w$ | $(w+3)/2$ |

The witness uses a zero first metric output. Tying uses the embedding readout and zero metric biases. Untying allows free biases and readout. Reuse assumes orthogonal rotations composing by offset, with eigenvalue $-1$ excluded through gaps $w$ for cyclic reuse and $w-1$ for the anchor. Frames need distinct rotary nodes. At maximal query rank one needs $w+\nu$ earlier rows. At width 64 with two probes, 33 calls use 67 positions separately or 99 at the final tied endpoint.

## Reading order

1. **Intervention.** In `mixedResponse` and `centeredResponse` hold the endpoint query, keys, values, other heads and incoming residuals fixed. Require $Q^\top U=0$ and $U^\top U=I_\nu$ on earlier rotated queries. Smoothness and shift invariance turn the half mixed derivative into $J\Pi(X^\top Y)$.
2. **Recovery.** With nonempty probes, `reversible`, `sameWireSizes` and `exactResponse` use full visible rank on the centered symmetric quotient to obtain a real left inverse. Price equality needs monotonicity.
3. **Linear measurements.** For $w=d\ge3$, `cyclicInjective` uses distinct nodes and overlapping windows. `callMinimum` gives $k=\lfloor w/2\rfloor+1$. A nonzero limiting minor supplies a finite witness for `analyticTransfer`.
4. **Network.** Check `routedTraining`, `networkResponse` and `routedDimension`. Require valid sums, masks, a nonempty metric stack, positive floors and power base, regularity and zero first metric output at the witness. Tying uses the embedding readout and zero metric biases. Untying permits free readout and biases. Require $w\mid M$ and $k\min(w,M-1,v-1)\ge w(w+1)/2-1$.
5. **Layouts.** With $\nu\ge2$ and orthogonal rotations, `routedDistinct` uses $M\ge2w$ and $v\ge w+k+1$. `routedCyclic` uses $M\ge w+1$, $v=w+1$. `routedAnchor` uses $M=v=w$. Reuse requires the offset law and exclusion of eigenvalue $-1$ through gaps $w$ and $w-1$, respectively.
6. **Frames.** `routedFrames` needs observability, ordered positions, free query bias and distinct conjugate rotary nodes, including 1 at odd width. Generic frames require at least $w+\nu$ earlier positions. `logOdds` recovers centered logits. For $w=M=v=64$ the anchor gives $33\cdot63=2079$. With two probes allow 67 positions per untied call and 99 at the last tied endpoint. At width 63, wide cyclic reuse takes 32 calls and the anchor takes 33. Recompute the full Gram before masking each prefix. Generic visibility gives no conditioning guarantee at fixed weights.

## Proof index

Each statement link opens the independent Challenge. The adjacent link points to the module that proves it. The [source record](formalization.yaml) identifies the mathematical sources, extensions and AI contributions.

| Selected statement | Proof module | Scope |
| --- | --- | --- |
| [`PLGAVisibility.mixedResponse`](Challenge.lean#L597) | [`Solution`](Solution.lean#L22) | **Manuscript** · For an orthonormal perturbation frame perpendicular to Q, the mixed derivative of a smooth Gram readout is its differential on the symmetric cross term. |
| [`PLGAVisibility.cyclicInjective`](Challenge.lean#L605) | [`Solution`](Solution.lean#L36) | **Manuscript** · Distinct real nodes make the augmented cyclic measurement injective on the full symmetric coordinate space. |
| [`PLGAVisibility.callMinimum`](Challenge.lean#L607) | [`Solution`](Solution.lean#L42) | **Manuscript** · A linear array with d readings per call and one scalar constraint can be injective only with at least floor(d/2)+1 calls. |
| [`PLGAVisibility.analyticTransfer`](Challenge.lean#L609) | [`Solution`](Solution.lean#L48) | **Manuscript** · An entrywise real analytic family is injective on an open dense set if a sequence of left transforms converges to the cyclic array. |
| [`PLGAVisibility.anchorKernel`](Challenge.lean#L614) | [`Solution`](Solution.lean#L60) | **Manuscript** · For a symmetric matrix of total sum zero, vanishing centered entries along the anchor row off the diagonal and at least one orientation of each remaining pair, including the remaining diagonal, force zero. |
| [`PLGAVisibility.narrowCount`](Challenge.lean#L618) | [`Solution`](Solution.lean#L70) | **Manuscript** · With d minus one readings per call, the dimension inequality has the exact threshold floor((d+3)/2). |
| [`PLGAVisibility.centeredResponse`](Challenge.lean#L621) | [`Solution`](Solution.lean#L78) | **Manuscript** · The first differential vanishes and half the mixed derivative equals the differential on the centered symmetric projection. Constant-shift invariance is explicit. |
| [`PLGAVisibility.centeredDimension`](Challenge.lean#L628) | [`Solution`](Solution.lean#L91) | **Manuscript** · The symmetric space perpendicular to the constant matrix has one fewer dimension than the unordered-pair space. |
| [`PLGAVisibility.reversible`](Challenge.lean#L630) | [`Solution`](Solution.lean#L96) | **Manuscript** · For a nonempty finite probe type, mutual restriction by linear maps holds exactly at full projected rank. |
| [`PLGAVisibility.priceEquality`](Challenge.lean#L634) | [`Solution`](Solution.lean#L105) | **Manuscript** · Full rank forces agreement of every ordinary price monotone under the two sitewise restrictions. |
| [`PLGAVisibility.sameWireSizes`](Challenge.lean#L640) | [`Solution`](Solution.lean#L117) | **Manuscript** · Full rank gives identical feasible auxiliary dimensions at each regrouped tensor power for the two coefficient arrays. |
| [`PLGAVisibility.throughCalls`](Challenge.lean#L645) | [`Solution`](Solution.lean#L125) | **Manuscript** · An injective differential factoring through k rows of b numbers each requires at least the dimension of the quotient. |
| [`PLGAVisibility.wideCount`](Challenge.lean#L649) | [`Solution`](Solution.lean#L132) | **Manuscript** · The dimension inequality with all feature columns gives the threshold floor of half the width plus one. |
| [`PLGAVisibility.modelAndVocab`](Challenge.lean#L651) | [`Solution`](Solution.lean#L137) | **Manuscript** · At the fewest calls with full score rows, the dimension inequality gives the sharp arithmetic thresholds for model width and vocabulary. |
| [`PLGAVisibility.windowBound`](Challenge.lean#L653) | [`Solution`](Solution.lean#L143) | **Manuscript** · At maximal query rank, an orthonormal earlier-query frame with the specified number of columns needs at least the sum of that count and the feature width in earlier positions. |
| [`PLGAVisibility.anchorArray`](Challenge.lean#L656) | [`Solution`](Solution.lean#L150) | **Manuscript** · The explicit Vandermonde panel with one inactive column is injective after adding the scalar constraint, including two active columns. |
| [`PLGAVisibility.activationLimit`](Challenge.lean#L658) | [`Solution`](Solution.lean#L155) | **Manuscript** · For either tying choice and any nonempty stack of positive floors, the normalized score-row differential converges to the masked centered row test. |
| [`PLGAVisibility.wideWitness`](Challenge.lean#L663) | [`Solution`](Solution.lean#L164) | **Manuscript** · With the cyclic bias or exponent mask, the normalized metric differential has independent columns for all sufficiently small native Grams along the sequence. |
| [`PLGAVisibility.narrowWitness`](Challenge.lean#L669) | [`Solution`](Solution.lean#L173) | **Manuscript** · The corresponding metric differential with one inactive column converges to the anchor array and is eventually injective. |
| [`PLGAVisibility.keyCovariance`](Challenge.lean#L675) | [`Solution`](Solution.lean#L182) | **Manuscript** · Positive mass on the zero symbol and all active symbols yields invertible key-value covariance when the relative orthogonal rotation has no minus-one eigenvector. |
| [`PLGAVisibility.suffixCompression`](Challenge.lean#L678) | [`Solution`](Solution.lean#L190) | **Manuscript** · Compressing two radial factors with a shared radial direction to an isometric key span preserves injectivity. |
| [`PLGAVisibility.postprocessed`](Challenge.lean#L681) | [`Solution`](Solution.lean#L197) | **Manuscript** · An analytic matrix family is generically injective when its transformed values factor through a panel and a postprocessing map with injective limits. |
| [`PLGAVisibility.orthogonalFrame`](Challenge.lean#L689) | [`Solution`](Solution.lean#L210) | **Manuscript** · At the sufficient window length there is an orthonormal left-null frame, and the entire Gram increment is the probe Gram. |
| [`PLGAVisibility.genericWindow`](Challenge.lean#L692) | [`Solution`](Solution.lean#L217) | **Manuscript** · An analytic query family with a complex Vandermonde witness has maximal rank on an open dense set. The intervention then needs at least the sum of feature width and probe count in earlier positions. |
| [`PLGAVisibility.decoderWitness`](Challenge.lean#L700) | [`Solution`](Solution.lean#L229) | **Manuscript** · A centered orthonormal embedding and shared query, key and value projections yield an injective centered logit differential for the explicit cyclic decoder. |
| [`PLGAVisibility.genericDecoder`](Challenge.lean#L708) | [`Solution`](Solution.lean#L241) | **Manuscript** · The explicit cyclic decoder has an injective centered Gram derivative on an open dense set of embeddings and shared projections. |
| [`PLGAVisibility.genericExtension`](Challenge.lean#L715) | [`Solution`](Solution.lean#L250) | **Manuscript** · Generic injectivity passes to an analytic family that realizes the decoder outputs on the selected symbols up to a common shift. |
| [`PLGAVisibility.affineWindow`](Challenge.lean#L725) | [`Solution`](Solution.lean#L266) | **Manuscript** · For arbitrary fixed hidden states and distinct rotary nodes the affine query projection generically has maximal rank. Repeated hidden states are allowed. |
| [`PLGAVisibility.allFrames`](Challenge.lean#L730) | [`Solution`](Solution.lean#L275) | **Manuscript** · For analytic hidden states and distinct rotary nodes, one open dense set of parameters supports exactly the frame sizes allowed by the earlier window length. |
| [`PLGAVisibility.repeatedCyclic`](Challenge.lean#L736) | [`Solution`](Solution.lean#L287) | **Manuscript** · The repeated cyclic panel has an injective centered Gram derivative on an open dense set of embeddings and shared projections including a query bias. |
| [`PLGAVisibility.repeatedAnchor`](Challenge.lean#L740) | [`Solution`](Solution.lean#L294) | **Manuscript** · The anchor panel has generic full rank with one unused feature coordinate and includes the zero-symbol endpoint when there are two positive symbols. |
| [`PLGAVisibility.networkDistinct`](Challenge.lean#L745) | [`Solution`](Solution.lean#L303) | **Manuscript** · For either tying choice and any vocabulary containing the specified symbols, the assigned panel has generically injective centered logit differential. |
| [`PLGAVisibility.networkCyclic`](Challenge.lean#L755) | [`Solution`](Solution.lean#L319) | **Manuscript** · The repeated cyclic panel has generic full rank in the analytic residual network with at least one more model coordinate than feature coordinates. |
| [`PLGAVisibility.networkAnchor`](Challenge.lean#L761) | [`Solution`](Solution.lean#L334) | **Manuscript** · With one unused feature coordinate, the anchor panel has generic full rank even at one head and the smallest prescribed vocabulary. |
| [`PLGAVisibility.networkBound`](Challenge.lean#L767) | [`Solution`](Solution.lean#L349) | **Manuscript** · Every injective panel satisfies the simultaneous score, centered model dimension and centered vocabulary bounds at every choice of weights. |
| [`PLGAVisibility.networkResponse`](Challenge.lean#L775) | [`Solution`](Solution.lean#L360) | **Manuscript** · The first derivative vanishes and half the mixed derivative equals the projected Gram differential. The initial metric layer applies row normalization before the trainable residual units. |
| [`PLGAVisibility.adjacentRotation`](Challenge.lean#L789) | [`Solution`](Solution.lean#L376) | **Manuscript** · The concrete adjacent rotations act on the reindexed vector by the prescribed two-coordinate formula, fix the unpaired coordinate and are orthogonal. |
| [`PLGAVisibility.adjacentReuse`](Challenge.lean#L792) | [`Solution`](Solution.lean#L383) | **Manuscript** · The adjacent rotations satisfy the repeated-panel rotation laws under the stated exclusion of the eigenvalue minus one at positive offsets. |
| [`PLGAVisibility.networkFrames`](Challenge.lean#L797) | [`Solution`](Solution.lean#L390) | **Manuscript** · For distinct rotary nodes the actual earlier query matrices simultaneously have maximal rank on one open dense set of network parameters. All frame lengths have the sharp threshold there. |
| [`PLGAVisibility.trainableWeights`](Challenge.lean#L809) | [`Solution`](Solution.lean#L408) | **Manuscript** · The independent weight coordinates admit all required settings. Two SwiGLU blocks per metric residual unit, a gated suffix and finite scalar computations for the other heads and earlier branches satisfy the regularity hypotheses. |
| [`PLGAVisibility.exactResponse`](Challenge.lean#L817) | [`Solution`](Solution.lean#L421) | **Manuscript** · For nonempty probes, width at least three and a nonempty finite token alphabet, full rank gives exactly the budgets at or above the centered ceiling. |
| [`PLGAVisibility.repeatedOrder`](Challenge.lean#L823) | [`Solution`](Solution.lean#L434) | **Manuscript** · The cyclic and anchor schedules give consecutive positions with the displayed endpoint, including the last zero of the smallest anchor panel. |
| [`PLGAVisibility.distinctOrder`](Challenge.lean#L826) | [`Solution`](Solution.lean#L440) | **Manuscript** · The tied prefixes and untied calls use exactly the specified rotations and position sums. |
| [`PLGAVisibility.orderedFrames`](Challenge.lean#L829) | [`Solution`](Solution.lean#L446) | **Manuscript** · On one open dense set the earlier query matrices in chronological order have maximal rank and the frame threshold is exact. |
| [`PLGAVisibility.routedStates`](Challenge.lean#L939) | [`Solution`](Solution.lean#L476) | **Manuscript** · The states used in the network readout agree with a recursive evaluation of the earlier residual layers. |
| [`PLGAVisibility.routedTraining`](Challenge.lean#L942) | [`Solution`](Solution.lean#L481) | **Manuscript** · Earlier attention and feed-forward blocks and parallel heads have analytic dependence on trainable weights. The required settings are attainable. |
| [`PLGAVisibility.routedDimension`](Challenge.lean#L945) | [`Solution`](Solution.lean#L486) | **Manuscript** · For any routed panel with an injective readout differential, the number of calls times the per-call capacity bounds the centered dimension. |
| [`PLGAVisibility.routedFrames`](Challenge.lean#L950) | [`Solution`](Solution.lean#L493) | **Manuscript** · In the trainable family with free query bias, an observable ordered panel with distinct rotary nodes gives a common open dense set for injectivity and the rank and frame criterion in every earlier window. |
| [`PLGAVisibility.routedDistinct`](Challenge.lean#L962) | [`Solution`](Solution.lean#L511) | **Manuscript** · The distinct panel has generic full rank with trainable earlier and parallel heads, for either tying choice. |
| [`PLGAVisibility.routedCyclic`](Challenge.lean#L966) | [`Solution`](Solution.lean#L517) | **Manuscript** · With d ≥ 3, at least two probes, model width ≥ d + 1 and the specified rotation law, the repeated cyclic panel has generic full rank in the routed family. |
| [`PLGAVisibility.routedAnchor`](Challenge.lean#L970) | [`Solution`](Solution.lean#L523) | **Manuscript** · The anchor panel has generic full rank in the routed model, including the smallest anchor schedule. |
| [`PLGAVisibility.logOdds`](Challenge.lean#L981) | [`Solution`](Solution.lean#L545) | **Extension** · For a finite nonempty vocabulary, centering log probabilities gives centered logits. Log odds are their pairwise differences and averaging those differences recovers each centered logit. |
