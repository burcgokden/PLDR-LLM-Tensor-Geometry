# Minimal cyclic measurements for centered Gram responses

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000005.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000005)

At width d ≥ 3, cyclic moments attain the minimum floor(d/2)+1 calls of d coordinates. The specified analytic decoder families have generic visibility. Frames count enumerated query rows. Implementing arbitrary row edits requires distinct, independently perturbable earlier slots excluding the endpoint. Under the response hypotheses, half the mixed derivative gives the centered Gram differential. For nonempty probes, full quotient rank characterizes reversibility and preserves every feasible label count.

**Burc Gokden** · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Selection](comparator.json) · [Metadata](formalization.yaml) · [Local checks](../README.md#local-checks)

For an actual decoder first check $k\min(d,M-1,v-1)\ge d(d+1)/2-1$ and the [sufficient layouts](observability.md#layouts-and-implementation). With $d=M=v=64$, the 33-call anchor with padding parameter $h=2$ and frame size $r=2$ uses 67 positions per untied call or 99 through the final tied endpoint. Recompute the full prefix before score masking. Generic rank gives no bound on conditioning at a trained checkpoint.

## What to check

The cyclic moment result gives an exact call count in its measurement model. The decoder theorems transport visibility through specified analytic families. Their trainability, routing, bias and positional hypotheses matter. They imply no guarantee for a particular trained network. The response bridge imports real tensor recovery from the shared package.

Use the [decoder proof map](observability.md#from-the-intervention-to-an-observable-decoder) to track the panel, trainability, genericity and simultaneous frame hypotheses.

## Mathematical guides

- [Minimal cyclic measurements for centered Gram responses](observability.md) · [Examples](examples/observability.py)

## Scope of the selected results

The routed decoder requires an analytic trainable family, valid call sums, positive floors and power base, and the stated layout and rotation conditions. In each call, let $Q$ have $a$ rows of rotated query lookups and $d$ columns. The [frame criterion](observability.md#query-rows-and-decoder-slots) counts these rows with multiplicity. At maximal rank, a frame with $r\ge1$ columns exists exactly when $a\ge d+r$.

`OrderedCall` specifies rotations and a sum. It allows repeated lookups. To implement arbitrary row edits in a decoder, require the map from earlier row indices to slots to be injective, with the endpoint outside its image. Each slot must be an independently perturbable earlier occurrence. Repeated token values can occupy different slots.

Hold the endpoint query, keys, values, incoming residuals and other heads fixed. For $Q^\top U=0$ and $U^\top U=I_r$, add $U(sX+tY)$ to the earlier rotated queries at the Gram input. Under the response hypotheses, the first variation vanishes and half the mixed derivative gives $J\Pi(X^\top Y)$. For $S=\mathrm{sym}(X^\top Y)$ and $E=\mathbf1\mathbf1^\top/d$, the representative $R=S(I-E)$ determines $\Pi(X^\top Y)=S-ESE=R+R^\top E$. The two coordinates can have different norms. With nonempty probes, full visible rank supplies a real left inverse. It gives no integral guarantee.

For $d\ge3$, a nonempty metric stack and model width $M$ divisible by $d$, the necessary count is $k\min(d,M-1,v-1)\ge d(d+1)/2-1$. The [four constructions](observability.md#layouts-and-implementation) use a layout parameter $h\ge2$. Distinct and cyclic layouts start with $h$ padding slots. The anchor starts with $h+1$.

| Layout | Model width $M$ | Vocabulary $v$ | Calls $k$ |
| --- | --- | --- | --- |
| Distinct probes | $\ge2d$ | $\ge d+k+1$ | $\lfloor d/2\rfloor+1$ |
| Even anchor | $d$ | $d$ | $d/2+1$ |
| Odd cyclic reuse | $2d$ | $d+1$ | $(d+1)/2$ |
| Odd single-head anchor | $d$ | $d$ | $(d+3)/2$ |

At the parameter $\theta$ where `networkResponse` evaluates the mixed derivative, require the first metric residual output matrix to satisfy `((W θ).metric 0).out = 0`. Both `trainableWeights` and `routedTraining` establish this equality at every parameter for either tying choice. For another analytic family, check it at each evaluation point. A zero matrix at a single rank witness gives no such guarantee elsewhere.

## Reading order

1. **Intervention.** `mixedResponse` and `centeredResponse` use the frame identities above. Check smoothness and the constant-shift invariance needed for the projected response.
2. **Recovery.** With nonempty probes, `reversible`, `sameWireSizes` and `exactResponse` use full visible rank on the centered symmetric quotient to obtain a real left inverse. Price equality needs monotonicity.
3. **Linear measurements.** For $d\ge3$, `cyclicInjective` uses distinct nodes and overlapping windows. `callMinimum` gives $k=\lfloor d/2\rfloor+1$. A nonzero limiting minor supplies a finite witness for `analyticTransfer`.
4. **Network.** Check `routedTraining`, `networkResponse` and `routedDimension`. Use valid sums and masks, a nonempty metric stack, positive floors and power base, regularity and the zero output condition above. Tying uses the embedding readout and zero operator biases. Untying permits a free readout and operator biases.
5. **Layouts.** With orthogonal rotations, `routedDistinct` uses $M\ge2d$ and $v\ge d+k+1$. For `routedCyclic` the bound $h\ge2$ counts padding positions. It uses $M\ge d+1$ and $v=d+1$. The single-head `routedAnchor` construction takes $M=v=d$. Reuse requires the offset composition law and exclusion of eigenvalue $-1$ through gaps $d$ and $d-1$, respectively.
6. **Frames.** `routedFrames` combines observability, ordered calls, free query bias and distinct conjugate rotary nodes, including 1 at odd width. It gives simultaneous maximal rank and the frame criterion for all positive sizes $r$ on one open dense parameter set. Check [slot access](observability.md#query-rows-and-decoder-slots) separately. At $d=M=v=64$ the anchor gives $33\cdot63=2079$. At width 63, wide cyclic reuse takes 32 calls and the anchor takes 33. `logOdds` recovers centered logits.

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
| [`PLGAVisibility.windowBound`](Challenge.lean#L653) | [`Solution`](Solution.lean#L143) | **Manuscript** · At maximal query rank, a frame of positive size r requires at least d + r rows in the enumerated query matrix of width d. |
| [`PLGAVisibility.anchorArray`](Challenge.lean#L656) | [`Solution`](Solution.lean#L150) | **Manuscript** · The explicit Vandermonde panel with one inactive column is injective after adding the scalar constraint, including two active columns. |
| [`PLGAVisibility.activationLimit`](Challenge.lean#L658) | [`Solution`](Solution.lean#L155) | **Manuscript** · For either tying choice and any nonempty stack of positive floors, the normalized score-row differential converges to the masked centered row test. |
| [`PLGAVisibility.wideWitness`](Challenge.lean#L663) | [`Solution`](Solution.lean#L164) | **Manuscript** · With the cyclic bias or exponent mask, the normalized metric differential has independent columns for all sufficiently small native Grams along the sequence. |
| [`PLGAVisibility.narrowWitness`](Challenge.lean#L669) | [`Solution`](Solution.lean#L173) | **Manuscript** · The corresponding metric differential with one inactive column converges to the anchor array and is eventually injective. |
| [`PLGAVisibility.keyCovariance`](Challenge.lean#L675) | [`Solution`](Solution.lean#L182) | **Manuscript** · Positive mass on the zero symbol and all active symbols yields invertible key-value covariance when the relative orthogonal rotation has no minus-one eigenvector. |
| [`PLGAVisibility.suffixCompression`](Challenge.lean#L678) | [`Solution`](Solution.lean#L190) | **Manuscript** · Compressing two radial factors with a shared radial direction to an isometric key span preserves injectivity. |
| [`PLGAVisibility.postprocessed`](Challenge.lean#L681) | [`Solution`](Solution.lean#L197) | **Manuscript** · An analytic matrix family is generically injective when its transformed values factor through a panel and a postprocessing map with injective limits. |
| [`PLGAVisibility.orthogonalFrame`](Challenge.lean#L689) | [`Solution`](Solution.lean#L210) | **Manuscript** · Every query matrix of width d with at least d + r rows admits an orthonormal left-null frame with r columns. The Gram increment equals the probe Gram. |
| [`PLGAVisibility.genericWindow`](Challenge.lean#L692) | [`Solution`](Solution.lean#L217) | **Manuscript** · The complex Vandermonde witness gives maximal rank on an open dense set of the analytic query family. A positive frame size r then requires at least d + r enumerated rows. |
| [`PLGAVisibility.decoderWitness`](Challenge.lean#L700) | [`Solution`](Solution.lean#L229) | **Manuscript** · A centered orthonormal embedding and shared query, key and value projections yield an injective centered logit differential for the explicit cyclic decoder. |
| [`PLGAVisibility.genericDecoder`](Challenge.lean#L708) | [`Solution`](Solution.lean#L241) | **Manuscript** · The explicit cyclic decoder has an injective centered Gram derivative on an open dense set of embeddings and shared projections. |
| [`PLGAVisibility.genericExtension`](Challenge.lean#L715) | [`Solution`](Solution.lean#L250) | **Manuscript** · Generic injectivity passes to an analytic family that realizes the decoder outputs on the selected symbols up to a common shift. |
| [`PLGAVisibility.affineWindow`](Challenge.lean#L725) | [`Solution`](Solution.lean#L266) | **Manuscript** · For arbitrary fixed hidden states and distinct rotary nodes the affine query projection generically has maximal rank. Repeated hidden states are allowed. |
| [`PLGAVisibility.allFrames`](Challenge.lean#L730) | [`Solution`](Solution.lean#L275) | **Manuscript** · For analytic hidden states and distinct rotary nodes, one open dense set works for every positive frame size r. A frame exists there exactly when the query matrix has at least d + r rows. |
| [`PLGAVisibility.repeatedCyclic`](Challenge.lean#L736) | [`Solution`](Solution.lean#L287) | **Manuscript** · The repeated cyclic panel has an injective centered Gram derivative on an open dense set of embeddings and shared projections including a query bias. |
| [`PLGAVisibility.repeatedAnchor`](Challenge.lean#L740) | [`Solution`](Solution.lean#L294) | **Manuscript** · The anchor panel has generic full rank with one unused feature coordinate and includes the zero-symbol endpoint when there are two positive symbols. |
| [`PLGAVisibility.networkDistinct`](Challenge.lean#L745) | [`Solution`](Solution.lean#L303) | **Manuscript** · For either tying choice and any vocabulary containing the specified symbols, the assigned panel has generically injective centered logit differential. |
| [`PLGAVisibility.networkCyclic`](Challenge.lean#L755) | [`Solution`](Solution.lean#L319) | **Manuscript** · The repeated cyclic panel has generic full rank in the analytic residual network with at least one more model coordinate than feature coordinates. |
| [`PLGAVisibility.networkAnchor`](Challenge.lean#L761) | [`Solution`](Solution.lean#L334) | **Manuscript** · With one unused feature coordinate, the anchor panel has generic full rank even at one head and the smallest prescribed vocabulary. |
| [`PLGAVisibility.networkBound`](Challenge.lean#L767) | [`Solution`](Solution.lean#L349) | **Manuscript** · Every injective panel satisfies the simultaneous score, centered model dimension and centered vocabulary bounds at every choice of weights. |
| [`PLGAVisibility.networkResponse`](Challenge.lean#L775) | [`Solution`](Solution.lean#L360) | **Manuscript** · The first metric output matrix must vanish at the evaluation parameter. Under the stated hypotheses the first derivative vanishes and half the mixed derivative equals the projected Gram differential. |
| [`PLGAVisibility.adjacentRotation`](Challenge.lean#L789) | [`Solution`](Solution.lean#L376) | **Manuscript** · The concrete adjacent rotations act on the reindexed vector by the prescribed two-coordinate formula, fix the unpaired coordinate and are orthogonal. |
| [`PLGAVisibility.adjacentReuse`](Challenge.lean#L792) | [`Solution`](Solution.lean#L383) | **Manuscript** · The adjacent rotations satisfy the repeated-panel rotation laws under the stated exclusion of the eigenvalue minus one at positive offsets. |
| [`PLGAVisibility.networkFrames`](Challenge.lean#L797) | [`Solution`](Solution.lean#L390) | **Manuscript** · With free weights, regularity and the stated rotations with distinct nodes, the enumerated query matrices simultaneously have maximal rank and the exact positive frame threshold on one open dense set. Slot lookups may repeat. |
| [`PLGAVisibility.trainableWeights`](Challenge.lean#L809) | [`Solution`](Solution.lean#L408) | **Manuscript** · The independent weights realize the required settings and fix the first metric output matrix to zero at every parameter. The two SwiGLU blocks per metric residual unit, gated suffix and stated earlier and parallel branches satisfy the regularity hypotheses. |
| [`PLGAVisibility.exactResponse`](Challenge.lean#L817) | [`Solution`](Solution.lean#L421) | **Manuscript** · For nonempty probes, width at least three and a nonempty finite token alphabet, full rank gives exactly the budgets at or above the centered ceiling. |
| [`PLGAVisibility.repeatedOrder`](Challenge.lean#L823) | [`Solution`](Solution.lean#L434) | **Manuscript** · The cyclic and anchor schedules give consecutive positions with the displayed endpoint, including the last zero of the smallest anchor panel. |
| [`PLGAVisibility.distinctOrder`](Challenge.lean#L826) | [`Solution`](Solution.lean#L440) | **Manuscript** · The tied prefixes and untied calls use exactly the specified rotations and position sums. |
| [`PLGAVisibility.orderedFrames`](Challenge.lean#L829) | [`Solution`](Solution.lean#L446) | **Manuscript** · On one open dense set the enumerated query matrices have maximal rank and the exact positive frame threshold. The rotation and sum conditions in OrderedCall permit repeated slot lookups. |
| [`PLGAVisibility.routedStates`](Challenge.lean#L939) | [`Solution`](Solution.lean#L476) | **Manuscript** · The states used in the network readout agree with a recursive evaluation of the earlier residual layers. |
| [`PLGAVisibility.routedTraining`](Challenge.lean#L942) | [`Solution`](Solution.lean#L481) | **Manuscript** · Earlier attention, feed-forward blocks and parallel heads have analytic dependence on trainable weights. The required settings are attainable and the first metric output matrix vanishes at every parameter. |
| [`PLGAVisibility.routedDimension`](Challenge.lean#L945) | [`Solution`](Solution.lean#L486) | **Manuscript** · For any routed panel with an injective readout differential, the number of calls times the per-call capacity bounds the centered dimension. |
| [`PLGAVisibility.routedFrames`](Challenge.lean#L950) | [`Solution`](Solution.lean#L493) | **Manuscript** · Given observability, ordered calls, free query bias and distinct rotary nodes, one open dense set gives an injective readout differential and maximal query rank in every call. A positive frame size r is feasible exactly when the query matrix has at least d + r enumerated rows. Arbitrary row edits require distinct, independently perturbable earlier slots excluding the endpoint. |
| [`PLGAVisibility.routedDistinct`](Challenge.lean#L962) | [`Solution`](Solution.lean#L511) | **Manuscript** · The distinct panel has generic full rank with trainable earlier and parallel heads, for either tying choice. |
| [`PLGAVisibility.routedCyclic`](Challenge.lean#L966) | [`Solution`](Solution.lean#L517) | **Manuscript** · For d ≥ 3, M ≥ d + 1, at least two padding positions, valid floors and the specified rotation law, the repeated cyclic panel is observable in the routed family. The separate routedFrames theorem gives the frame criterion. |
| [`PLGAVisibility.routedAnchor`](Challenge.lean#L970) | [`Solution`](Solution.lean#L523) | **Manuscript** · The anchor panel has generic full rank in the routed model, including the smallest anchor schedule. |
| [`PLGAVisibility.logOdds`](Challenge.lean#L981) | [`Solution`](Solution.lean#L545) | **Extension** · For a finite nonempty vocabulary, centering log probabilities gives centered logits. Log odds are their pairwise differences and averaging those differences recovers each centered logit. |
