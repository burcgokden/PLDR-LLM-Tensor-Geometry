# Response compression and numerical rank under call selection

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000171.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000171)

A common mixture of unit directions constrains numerical rank under every nonnegative weighting of whole calls. It can exclude a rank that passes every individual directional test. A rank shortfall bounds the conditioning of any exact left inverse. In orthonormal coordinates the singular spectrum also determines optimal compression of a nonzero centered differential.

**Burc Gokden** · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Selection](comparator.json) · [Metadata](formalization.yaml) · [Local checks](../README.md#local-checks)

## What to check

The compression theorem uses a nonzero differential expressed in orthonormal Frobenius coordinates. The selection results instead ask how many singular values of a stack exceed a strict fraction of its own operator norm. The extension covers subsets and nonnegative weights on whole calls, including repetitions. [Proofs.Coupled](Proofs/Coupled.lean) combines ordered weight inequalities with the pooled spectrum and sorted directional energies. [Common mixtures](selection.md#mix-before-sorting) average energies within calls before sorting. A numerical pilot or a feasibility claim for a trained decoder lies outside these statements.

In the [128-token data](../../pilot/README.md#checking-the-128-token-rank-bounds), a uniform upper bound can coexist with full count at a smaller cutoff. At $10^{-8}$ model 1 head 12 has count at most **1,997** under any nonnegative weighting by the [127-row certificate](../../pilot/README.md#a-new-reference-and-127-directions). The earlier 115-row test gives 1,999. On head 10 the 138-row bound is 1,995. At $10^{-9}$ equal weights already give 2,079. These finite calculations use the saved binary64 representation.

## Mathematical guides

- [Output spectrum and optimal compression of the centered response](compression.md) · [Examples](examples/compression.py)
- [Numerical rank bounds for selection and weighting of calls](selection.md) · [Examples](examples/selection.py)

## Scope of the selected results

Mix energies with common probabilities before sorting. Use the strict cutoff of the weighted stack. Relative energy requires orthonormal Frobenius coordinates, a positive probe count and a nonzero response.

The coefficient Gram is $\nu JJ^\top$. Optimal linear output compression retains the largest products of $\sigma_i(J)^2/\|J\|_F^2$. A prescribed input direction can retain zero. A separate QR per call preserves the input Gram. Comparing output prediction errors across calls requires a common output basis.

## Reading order

1. **Weighting.** Begin with the [three-row example](selection.md#mix-before-sorting). For $p$ blocks on $n$ inputs with ranks at most $b_r\ge1$, `coupled_mixture` uses one distribution across calls. For $\tau>0$ check $0<r\le\min(n,pb_r)$ and $\lambda_r>0$ before testing the strict sum in `coupled`.
2. **Conditioning.** `zero_stack` and `repetitions` include zero weights and repeated calls. `inverse_bound` applies to any exact left inverse when the strict count drops below $n$. [Two further implications](selection.md#two-checks-on-a-fixed-panel) use rescaling and common test directions.
3. **Compression.** For $\nu>0$ probes and orthonormal quotient coordinates, `covariance` gives $\nu JJ^\top$. With $J\ne0$, `spectrum_and_rate` keeps the largest $b_o$ product probabilities on $N$ copies. The entropy limit allows subexponential slack. A fixed input direction can retain zero.

## Proof index

Each statement link opens the independent Challenge. The adjacent link points to the module that proves it. The [source record](formalization.yaml) identifies the mathematical sources, extensions and AI contributions.

| Selected statement | Proof module | Scope |
| --- | --- | --- |
| [`PLGACompression.evaluate`](Challenge.lean#L94) | [`Proofs.Compression`](Proofs/Compression.lean#L98) | **Manuscript** · The coefficient array evaluates the contraction on two arbitrary input matrices. |
| [`PLGACompression.covariance`](Challenge.lean#L100) | [`Proofs.Compression`](Proofs/Compression.lean#L34) | **Manuscript** · The token factor multiplies the output covariance by its cardinality. |
| [`PLGACompression.direction`](Challenge.lean#L106) | [`Proofs.Compression`](Proofs/Compression.lean#L50) | **Manuscript** · For a unit input direction, the retained fraction is the squared response norm divided by the total squared Frobenius norm. |
| [`PLGACompression.spectrum_and_rate`](Challenge.lean#L113) | [`Proofs.Compression`](Proofs/Compression.lean#L73) | **Manuscript** · A nonzero centered response with nonempty probes admits optimal one-copy and product factorizations and an entropy rate with a strong converse in orthonormal coordinates. |
| [`PLGASelection.smallest`](Challenge.lean#L178) | [`Proofs.Selection`](Proofs/Selection.lean#L27) | **Extension** · The minimum over k-subsets is attained by k smallest directional energies, with multiplicities. |
| [`PLGASelection.deletion`](Challenge.lean#L189) | [`Proofs.Selection`](Proofs/Selection.lean#L73) | **Extension** · The bound applies to every equal-weight subset with at least k calls. |
| [`PLGASelection.weighted`](Challenge.lean#L194) | [`Proofs.Selection`](Proofs/Selection.lean#L108) | **Extension** · A bound for every allowed number of heavy calls implies the minimum over these bounds. |
| [`PLGASelection.zero_stack`](Challenge.lean#L201) | [`Proofs.Selection`](Proofs/Selection.lean#L153) | **Extension** · The zero matrix has numerical rank zero at every cutoff. |
| [`PLGASelection.repetitions`](Challenge.lean#L205) | [`Proofs.Selection`](Proofs/Selection.lean#L161) | **Extension** · The stack with repeated calls and the square-root weighted stack have identical numerical ranks. |
| [`PLGASelection.inverse_bound`](Challenge.lean#L161) | [`SpectralCore.Cutoff`](../Shared/SpectralCore/Cutoff.lean#L185) | **Extension** · For τ > 0 a strict numerical rank deficit implies ‖L‖‖A‖ ≥ 1/τ for every exact left inverse L. |
| [`PLGASelection.coupled`](Challenge.lean#L232) | [`Proofs.Coupled`](Proofs/Coupled.lean#L141) | **Follow-up** · A strict sum bound couples all deletion counts for any nonnegative whole-call weighting. |
| [`PLGASelection.coupled_mixture`](Challenge.lean#L249) | [`Proofs.Mixture`](Proofs/Mixture.lean#L14) | **Follow-up** · Use one probability distribution on a finite family of unit directions. Average energies within each call before sorting and apply the strict coupled bound. |

### Further results for fixed panels

[Four additional lemmas](Proofs/Panel.lean) cover normalization, two common directions, finite mixtures and a subspace trace bound. See the [matrix hypotheses and examples](selection.md#two-further-implications-for-all-weightings) and the [numerical checks](../../pilot/README.md#checking-the-128-token-rank-bounds). The latter begin with specific binary64 matrices. The twelve selected proofs do not rely on those measurements.
