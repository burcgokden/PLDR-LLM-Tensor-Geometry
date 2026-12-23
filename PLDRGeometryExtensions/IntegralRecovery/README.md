# Exact integer recovery and fixed-grid distortion of polarized Gram tensors

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000124.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000124)

Integer recovery reaches the sharp label count with input two unchanged. The feature maps can be chosen before the token type, even at power zero. For width w ≥ 3, N ≥ 1 and a finite nonempty token set, the minimum for recovering XᵀY from ordinary or right-centered polarization is ⌈(w²/r)^N⌉, where r = w(w+1)/2 minus one for centering. The label acts on input one and the output. One splitting on extracted slices works over every commutative ring with identity. Relative squared loss attains a minimum on each fixed dyadic grid. For a > 0 the fixed grid forces a positive loss below threshold. For N ≥ 1 and a > 0 the minimum is zero exactly at or above the threshold. The uniform asymptotic law assumes a_N > 0 and b_N/a_N → 0.

**Burc Gokden** · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Selection](comparator.json) · [Metadata](formalization.yaml) · [Local checks](../README.md#local-checks)

With one label and no correction, [`one_label_centered`](Proofs/OneLabel.lean) attains the centered loss $1-(r/w^2)^N$ on every grid $b\ge N$. Its integral construction changes both inputs. The [argument and examples](distortion.md#the-centered-one-label-minimum) supplement the 40 selections.

## What to check

Start with `integerAllPowers` for exact recovery and [the identity construction](integer.md#identity-at-the-second-input) for `fixedSecond`. A single observed symmetric value cannot in general determine the ordered matrix. The site maps act on the bilinear operation. For a > 0, `grid_lower` bounds every feasible loss. On a fixed grid, scaling by 4^b |T| w^(2N) gives a nonempty subset of the natural numbers, so `distortion_mem_lossSet` gives a minimum. For N ≥ 1 and a > 0, `zero_loss_iff` identifies precisely when it vanishes.

Write δ = r/w², where r is the symmetric rank, adjusted by one for centering. For **a > 0**, any N ≥ 0 and grid exponent b ≥ 0, the minimum loss satisfies

$$
D \ge 4^{-b}\max(0,1-m\delta^N).
$$

For a > 0 this bound is positive below the exact threshold. At a = 0 a free correction can absorb the whole target even with zero labels. Forbidding corrections forces unit loss at zero labels. At the threshold, the integer construction realizes the target exactly. Taking the dyadic numerator equal to the target scaled by 2ᵇ and both errors zero satisfies both optional flags. This proves the equivalence for any finite nonempty token set, w ≥ 3, N ≥ 1, a > 0 and b ≥ 0. It says nothing about a uniform positive gap as b increases. For a > 0 at centered width four and power four, nine labels leave a positive gap and ten attain zero loss.

## Mathematical guides

- [Exact integer recovery of polarized Gram tensors at every tensor power](integer.md) · [Examples](examples/integer.py)
- [Uniform distortion for polarized Gram tensors with simultaneous errors](distortion.md) · [Examples](examples/distortion.py)
- [Existence of a minimum](Proofs/Attainment.lean) · [Zero-loss proof](Proofs/ZeroLoss.lean) · [Exact threshold checks](examples/zero_loss.py)

## Scope of the selected results

Choose the integer feature maps before the token alphabet. Input two is the identity. The raw polarization uses rational coefficients. The extracted integral splitting works over every commutative ring with identity.

At width $w\ge3$ the ceiling applies to a finite nonempty token set, including when the maps mix tokens. The uniform identity construction also allows $N=0$. Each fixed grid has a minimizer at $a=0$ as well. An allowed integral correction can then absorb the target. The one-label centered construction with $b\ge N$ requires $H=0$ and changes both inputs.

## Reading order

1. **From slices to labels.** Take $w=d+2\ge3$ and a finite nonempty token set. Read `centeredExtraction`, `centeredFourTen` and `integerAllPowers`. Each label supplies at most $r^N$ dimensions toward $w^{2N}$. At centered width four and $N=4$, nine labels supply 59,049 of the required 65,536. The construction uses ten.
2. **Fixing the second input.** In `fixedSecond` the maps precede the choice of tokens. A square rational left inverse is also a right inverse. This moves the integral factor to the output without assuming its inverse is integral.
3. **Grid and limit.** Read `distortion_mem_lossSet` before `grid_lower` and `zero_loss_iff`. In `uniform` keep $a_N>0$ and $b_{g,N}/a_N\to0$. The [two additional grid proofs](distortion.md#when-precision-stops-mattering) apply under separate restrictions on corrections and sites.

## Proof index

Each statement link opens the independent Challenge. The adjacent link points to the module that proves it. The [source record](formalization.yaml) identifies the mathematical sources, extensions and AI contributions.

| Selected statement | Proof module | Scope |
| --- | --- | --- |
| [`IntegralSlices.centeredExtraction`](Challenge.lean#L188) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L17) | **Manuscript** · Two mutually inverse integer matrices realize every symmetric zero-corner slice by congruence from a row-centered integral test in the rational polarization. |
| [`IntegralSlices.everyPower`](Challenge.lean#L198) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L27) | **Manuscript** · One integer right inverse works by tensor powers over every commutative ring. The statement concerns the extracted presentation. |
| [`IntegralSlices.capacity`](Challenge.lean#L206) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L35) | **Manuscript** · Any integer right inverse with one copy of the slice coordinates per label obeys the dimension bound, even with unrestricted columns. |
| [`IntegralSlices.optimalWhenRounded`](Challenge.lean#L214) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L43) | **Manuscript** · Whenever one fewer than two to the N labels has insufficient capacity, the Boolean-word construction has minimum label count. |
| [`IntegralSlices.fourCopies`](Challenge.lean#L225) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L54) | **Manuscript** · The rounding hypothesis holds at feature width 64 through the fourth power, with either choice of slots. |
| [`IntegralSlices.allSitesBound`](Challenge.lean#L230) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L59) | **Manuscript** · The lower bound allows arbitrary token mixing and arbitrary integer input maps. |
| [`IntegralSlices.uniformOneExtra`](Challenge.lean#L236) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L65) | **Manuscript** · One label above the output cut suffices at every power for both polarizations. After extraction the same integral coefficients work in every commutative ring. |
| [`IntegralSlices.ordinaryOddAllPowers`](Challenge.lean#L243) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L73) | **Manuscript** · For every odd width at least three, the integer threshold for the ordinary form equals the ceiling at every power. |
| [`IntegralSlices.exactByGrowth`](Challenge.lean#L250) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L81) | **Manuscript** · The explicit integer recurrence gives a sufficient arithmetic test for sharpness on the rational tensor and on its integral presentation. |
| [`IntegralSlices.exactWidth64`](Challenge.lean#L257) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L89) | **Manuscript** · Both forms attain the sharp threshold at every positive power through 79 at width 64. |
| [`IntegralSlices.primeCriterion`](Challenge.lean#L264) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L96) | **Manuscript** · For a fixed family of integer left matrices, testing every prime suffices for integral recovery. The same family must work at all primes. |
| [`IntegralSlices.exactThreeCarry`](Challenge.lean#L271) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L103) | **Manuscript** · A second arithmetic test reuses kernel elements to gain a row in the next tensor factor. |
| [`IntegralSlices.exactThreeCentered`](Challenge.lean#L279) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L111) | **Manuscript** · The centered form has the sharp threshold through power eleven at width three, including six labels at power three and nineteen at power five. |
| [`IntegralSlices.exactSixOrdinary`](Challenge.lean#L286) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L118) | **Manuscript** · The ordinary form has the sharp threshold through power 41 at width six. The square uses three labels. |
| [`IntegralSlices.exactFourCentered`](Challenge.lean#L293) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L125) | **Manuscript** · The minimum at centered width four is six labels at power three and eighteen at power five. |
| [`IntegralSlices.firstTwoPowers`](Challenge.lean#L300) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L132) | **Manuscript** · The first and second powers attain the dimension bound at every width for both forms. |
| [`IntegralSlices.cubeThreshold`](Challenge.lean#L307) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L139) | **Manuscript** · The third power attains the dimension bound at every width for both forms. |
| [`IntegralSlices.wideThreshold`](Challenge.lean#L314) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L146) | **Manuscript** · The repeated pair is optimal whenever the width is at least N times two to the power N. |
| [`IntegralSlices.exactByTransfer`](Challenge.lean#L322) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L154) | **Manuscript** · At centered widths from four onward, carrying one row across adjacent factors yields another sufficient arithmetic test for exactness. |
| [`IntegralSlices.exactThreshold`](Challenge.lean#L329) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L161) | **Manuscript** · The site problem and the extracted ring problem have the same exact threshold throughout the stated arithmetic range. |
| [`IntegralSlices.finitePrimeTest`](Challenge.lean#L336) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L168) | **Manuscript** · One nonzero compressed determinant reduces the integral right inverse test for that family to its finitely many prime divisors. |
| [`IntegralSlices.pencilThreshold`](Challenge.lean#L342) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L174) | **Manuscript** · A full row rank convolution and separate local solutions at the specified primes suffice to attain the ceiling. The existence of the pencil is an explicit hypothesis. |
| [`IntegralSlices.restrictedImage`](Challenge.lean#L395) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L183) | **Manuscript** · Over any field, a common column subspace bounds the dimension of an arbitrary family of box slices at every tensor power. |
| [`IntegralSlices.uniformLocalRank`](Challenge.lean#L403) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L191) | **Manuscript** · Under both rectangular inequalities, the rank of the box map after a linear test gives the required codimension bound for all labels. |
| [`IntegralSlices.finiteFieldRectangle`](Challenge.lean#L419) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L200) | **Manuscript** · Over every finite field the proportion of non-surjective systems is at most 4/(p^4-1) under the two rectangular hypotheses. A surjective system exists. |
| [`IntegralSlices.finitePrimeRectangle`](Challenge.lean#L428) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L209) | **Manuscript** · One integral tuple has full rational rank and works simultaneously at any prescribed finite set of primes under the rectangular hypotheses. |
| [`IntegralSlices.integralRectangle`](Challenge.lean#L451) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L219) | **Manuscript** · Under the two rectangular inequalities, a single integral tuple has a right inverse over the integers. Its reduction works at every prime. |
| [`IntegralSlices.blockThreshold`](Challenge.lean#L459) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L228) | **Manuscript** · Every split satisfying the two integral rectangular tests attains the exact threshold, including both the original site maps and the extracted identity over commutative rings. |
| [`IntegralSlices.windowThreshold`](Challenge.lean#L466) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L235) | **Manuscript** · Both forms attain the threshold at every width through power 11 and at widths 3 through 64 through power 256, except centered width 4 at power 4. |
| [`IntegralSlices.exactExceptFourth`](Challenge.lean#L475) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L244) | **Manuscript** · For every width at least three and every power, the site and extracted integer problems both attain the sharp threshold, except possibly at centered width four and power four. |
| [`IntegralSlices.allPowersIffFourth`](Challenge.lean#L483) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L252) | **Manuscript** · The conjunction of the full site and extracted thresholds is equivalent to the extracted ten-label statement for centered width four and power four. |
| [`IntegralSlices.centeredFourTen`](Challenge.lean#L491) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L260) | **Manuscript** · Ten labels suffice over the integers. An integral right inverse supplies the last four output rows of a 256-row construction. |
| [`IntegralSlices.integerAllPowers`](Challenge.lean#L497) | [`SliceCore.IntegralSolution`](../Shared/SliceCore/IntegralSolution.lean#L266) | **Manuscript** · For both forms at every width at least three and every positive power, the original integer site problem and the extracted problem each admit recovery exactly at or above the ceiling. |
| [`PLGADistortion.finite_bounds`](Challenge.lean#L579) | [`Proofs.Uniform`](Proofs/Uniform.lean#L60) | **Manuscript** · For a > 0 and N ≥ 0 both polarizations satisfy finite upper and lower bounds on the minimum. |
| [`PLGADistortion.uniform`](Challenge.lean#L585) | [`Proofs.Uniform`](Proofs/Uniform.lean#L70) | **Manuscript** · For a_N > 0 and b_N/a_N → 0 the additive error tends to zero uniformly over budgets and token spaces. |
| [`PLGADistortion.half`](Challenge.lean#L592) | [`Proofs.Uniform`](Proofs/Uniform.lean#L91) | **Manuscript** · For a_N > 0 and b_N/a_N → 0 the loss tends to one half at half the exact label scale. |
| [`PLGADistortion.grid_lower`](Challenge.lean#L600) | [`Proofs.Grid`](Proofs/Grid.lean#L80) | **Extension** · For a > 0 and N ≥ 0 the minimum is at least the clipped deficit divided by 4^b for both forms and all four flag settings. |
| [`PLGADistortion.zero_loss_iff`](Challenge.lean#L605) | [`Proofs.ZeroLoss`](Proofs/ZeroLoss.lean#L38) | **Extension** · For N ≥ 1 and a > 0 the infimum is zero exactly when the label budget reaches the ceiling. This holds for all four flag choices and any dyadic exponent b. The forward implication uses a uniform lower bound and needs no minimizer. |
| [`PLGADistortion.distortion_mem_lossSet`](Challenge.lean#L610) | [`Proofs.Attainment`](Proofs/Attainment.lean#L37) | **Follow-up** · Every fixed grid admits a minimizing feasible loss for either polarization and all flag choices, even when N or a is zero. |
| [`IntegralSlices.fixedSecond`](Challenge.lean#L622) | [`Proofs.FixedSecond`](Proofs/FixedSecond.lean#L20) | **Follow-up** · At every N ≥ 0 the sharp threshold is equivalent to integral feature maps chosen uniformly in the finite token type, with input two fixed to the identity on the original rational coefficients. |
