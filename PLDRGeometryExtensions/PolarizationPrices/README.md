# Real recovery and Euclidean price bounds for polarized Gram tensors

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000062.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000062)

One fixed second map and signed permutations at input one give a cover at the optimal exponential rate. For width w ≥ 3, a finite nonempty token set and N ≥ 0, the unrestricted real label minimum is ⌈(w²/r)^N⌉ for r = w(w+1)/2 minus one for centering. Under the local price axioms, the optimal centered support entropy improves the lower bound on Euclidean price. The exact price remains open.

**Burc Gokden** · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Selection](comparator.json) · [Metadata](formalization.yaml) · [Local checks](../README.md#local-checks)

## What to check

The recovery theorem counts labels shared by the first input and the output. The price theorem evaluates a lower bound using a support law on the same ordinary or centered polarization. Optimizing that law gives a certified lower bound under the Price axioms. It does not settle the value of the price. At centered width four and power four, real recovery uses binary full rank. The integral construction must additionally split over the integers.

## Mathematical guides

- [Recovery from polarized Gram tensors with one shared index at every tensor power](recovery.md) · [Examples](examples/recovery.py)
- [Euclidean prices of ordinary and centered polarized Gram tensors](prices.md) · [Examples](examples/prices.py)

## Scope of the selected results

The structured cover restricts the first maps to signed permutations. Entropy fixes the optimal support marginals. Translating the optimum to a price requires explicit local axioms.

The logarithmic overhead is an upper bound for the constrained cover. Fixing input two alone preserves the exact budget. In `centered_optimum`, a circulation can change the optimizing joint law when $w\ge4$. In `centered_price`, assume half weights, power scaling, selection, local monotonicity, diagonal calibration and wire attachment to nonzero tensors. For $s>0$ tokens the lower bound in bits is $\log_2 s+\log_2(w^2-1)+\tfrac12\log_2((w+1)/(2w))$. Existence of a price satisfying the axioms on the whole Euclidean plane is a separate question.

## Reading order

1. **Structured cover.** In `recovery` the choice of $B$ precedes $N$. Input two uses powers of $B$ and input one uses signed permutations. At centered width 64 a single copy uses at most 19 labels by this construction. Necessity of the overhead is open.
2. **Real minimum.** `allPowers` gives two labels in that case. Fixing input two alone preserves the minimum by [integral recovery](../IntegralRecovery/integer.md#identity-at-the-second-input) and scalar extension.
3. **Price.** Read `Price`, `centered_optimum` and `centered_price` together. The weights are $1/2$ at all three sites. Under the local laws, maximizing half the sum of marginal entropies supplies a lower bound in bits. Several joint laws can achieve the same marginals.

## Proof index

Each statement link opens the independent Challenge. The adjacent link points to the module that proves it. The [source record](formalization.yaml) identifies the mathematical sources, extensions and AI contributions.

| Selected statement | Proof module | Scope |
| --- | --- | --- |
| [`PLGACover.recovery`](Challenge.lean#L171) | [`Proofs.Recovery`](Proofs/Recovery.lean#L17) | **Manuscript** · A single second map works at all powers with a sufficient budget for signed permutations at input one. Each list and output map precede the token choice. |
| [`PLGACover.sliceRank`](Challenge.lean#L182) | [`Proofs.Recovery`](Proofs/Recovery.lean#L28) | **Manuscript** · The output rank is the Nth power of the unordered pair count, reduced by one before exponentiation for centering. |
| [`PLGACover.necessaryLabels`](Challenge.lean#L191) | [`Proofs.Recovery`](Proofs/Recovery.lean#L37) | **Manuscript** · For nonempty tokens, every recovery obeys the output rank inequality, even when the two input legs are processed jointly. |
| [`PLGACover.optimalRate`](Challenge.lean#L207) | [`Proofs.Recovery`](Proofs/Recovery.lean#L53) | **Manuscript** · The minimum over all separate input maps and output maps has binary cost per copy converging to log base two of d squared over r. Each copy can have any fixed nonempty token alphabet. |
| [`PLGACover.oneFails`](Challenge.lean#L218) | [`Proofs.Recovery`](Proofs/Recovery.lean#L64) | **Manuscript** · At least two labels are necessary in the one-copy feature problem, even allowing a joint input map and arbitrary projection matrix. |
| [`PLGACover.twoSuffice`](Challenge.lean#L224) | [`Proofs.Recovery`](Proofs/Recovery.lean#L70) | **Manuscript** · For either ordinary or centered one-copy features, two labels suffice with the second input unchanged. |
| [`PLGACover.extendScalars`](Challenge.lean#L231) | [`Proofs.Recovery`](Proofs/Recovery.lean#L77) | **Manuscript** · Any integer site solution on the rational tensor gives a real restriction with the same number of labels, including arbitrary token mixing. |
| [`PLGACover.finiteBounds`](Challenge.lean#L241) | [`Proofs.Recovery`](Proofs/Recovery.lean#L87) | **Manuscript** · For both forms and all powers, the real minimum is the stated ceiling or one more. A site solution exists at the upper endpoint. |
| [`PLGACover.exactMinimum`](Challenge.lean#L251) | [`Proofs.Recovery`](Proofs/Recovery.lean#L102) | **Manuscript** · Throughout the explicit arithmetic range, the unrestricted minimum equals the ceiling and every larger dimension is feasible. |
| [`PLGACover.firstAndSecond`](Challenge.lean#L262) | [`Proofs.Recovery`](Proofs/Recovery.lean#L117) | **Manuscript** · For every feature width and either projection, the one-copy unrestricted minimum is two, and the two-copy minimum equals the ceiling. |
| [`PLGACover.blockMinimum`](Challenge.lean#L272) | [`Proofs.Recovery`](Proofs/Recovery.lean#L128) | **Manuscript** · The unrestricted real minimum is exact whenever the two rectangular tests pass, even if the integral recurrence does not apply. |
| [`PLGACover.finiteWindow`](Challenge.lean#L283) | [`Proofs.Recovery`](Proofs/Recovery.lean#L143) | **Manuscript** · Both forms attain the ceiling through power 11 at every width and through power 256 at widths 3 to 64. |
| [`PLGACover.allPowers`](Challenge.lean#L294) | [`Proofs.Recovery`](Proofs/Recovery.lean#L158) | **Manuscript** · For either projection and any nonempty token space the ceiling is the minimum. A label count is feasible exactly when it is at least that minimum. |
| [`PLGAPrice.flattening_price`](Challenge.lean#L473) | [`Proofs.RotatePrice`](Proofs/RotatePrice.lean#L71) | **Manuscript** · Proves Lemma 6.3 for all three cuts of a nonzero real tensor on the unit triangle. |
| [`PLGAPrice.tight_scalar`](Challenge.lean#L440) | [`Proofs.PolarPrice`](Proofs/PolarPrice.lean#L47) | **Manuscript** · Proves Proposition 6.2 for any law on a tight support and all nonnegative site coefficients. |
| [`PLGAPrice.polarized_prices`](Challenge.lean#L451) | [`Proofs.PolarPrice`](Proofs/PolarPrice.lean#L13) | **Manuscript** · Proves both inequalities and the strict improvement over recovery for either polarization. |
| [`PLGAPrice.centered_optimum`](Challenge.lean#L466) | [`Proofs.Optimal`](Proofs/Optimal.lean#L109) | **Manuscript** · Calculates and attains the maximum over all laws on the centered support, including the incident mass. |
| [`PLGAPrice.centered_price`](Challenge.lean#L460) | [`Proofs.PolarPrice`](Proofs/PolarPrice.lean#L32) | **Manuscript** · For a nonempty token set and a price satisfying the half-weight axioms, restoring the token wire yields the optimized lower bound in bits. |
