# Identifiability and stability of normalized Gram matrices

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000130.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000130)

At fixed query length the centered query rank decides whether compatible Grams form a ray or a singleton. This description assumes common gains and shifts, at most one zero gain and a positive normalization floor. The optimal squared completion constant depends on a Schur radius. The normalized inverse also needs a radial margin and a lower bound for the gain on centered directions.

**Burc Gokden** · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Selection](comparator.json) · [Metadata](formalization.yaml) · [Local checks](../README.md#local-checks)

## What to check

First identify the full class of Grams producing the same normalized rows. Fixed query length restricts this class through a rank condition. The second part controls perturbations under a positive margin, a gain bound on centered directions and Schur witnesses. In [Proofs.Optimal](Proofs/Optimal.lean) the two-component estimate separates the cross and centered blocks. Width-two secants prove sharpness for completion alone. Its factor equals one at zero radius and tends to two from the right. A different family tests amplification by the normalized inverse.

## Mathematical guides

- [Identifiability of normalized Gram matrices at fixed query length](identifiability.md) · [Examples](examples/identifiability.py)
- [Gram recovery with quadratic dependence on the completion bound](stability.md) · [Examples](examples/stability.py)

## Scope of the selected results

For the fixed-length fiber classification, assume a positive floor, common gains and shifts, and at most one zero gain. Sharpness concerns completion with bounded witnesses. Normalized inversion also uses the centered gain and a radial margin.

For $D=Q^\top Q$ and $C=I-\mathbf1\mathbf1^\top/w$, the observation fixes $B=DC$. At query length $s$ the compatible Grams are $B(CB)^\dagger B^\top+t\mathbf1\mathbf1^\top$ for $t\ge0$, with $t=0$ forced when $\mathrm{rank}(QC)=s$. Two missing gains allow collisions. See the [width-two analysis](stability.md#normalized-inversion-at-width-two) for the distinction between the completion constant and the normalized inverse.

## Reading order

1. **Normalized rows.** In each theorem the two queries share gains and shifts. `fiber` requires $\varepsilon>0$ and at most one zero gain. Centering recovers one missing coordinate. With two zero gains, `missingPair` gives a collision for every real $\varepsilon$ in Lean. If a row's radicand is nonpositive, Lean sets its square root to zero and division by zero gives zero, so the normalized row equals the shift. Ordinary normalization is undefined on that row. See the [width-two case](identifiability.md#the-floor-in-missingpair).
2. **Fixed length.** In `compatibleGrams` write $D=Q^\top Q$, $C=I-\mathbf1\mathbf1^\top/w$, $B=DC$, $K=CB$. Compatible Grams have the form $BK^\dagger B^\top+t\mathbf1\mathbf1^\top$ for $t\ge0$. If $\mathrm{rank}(QC)$ equals the query length, only $t=0$ is possible.
3. **Completion.** Each Gram needs its own $p\perp\mathbf1$ with $D(\mathbf1-p)=0$ and $\|p\|\le\sqrt w\,u$. [The sharp factor](Proofs/Optimal.lean) in `optimal_completion` and `factor_le` has $L(0)=1$ and right limit 2. `improved` adds the least centered gain $\kappa>0$ and radial margin $\mu>0$. Sharpness of the full normalized inverse remains open.

## Proof index

Each statement link opens the independent Challenge. The adjacent link points to the module that proves it. The [source record](formalization.yaml) identifies the mathematical sources, extensions and AI contributions.

| Selected statement | Proof module | Scope |
| --- | --- | --- |
| [`PLDRAffine.fiber`](Challenge.lean#L50) | [`Proofs.Fiber`](Proofs/Fiber.lean#L15) | **Manuscript** · Equality across possibly different query lengths is equivalent to a single offset shared by every Gram entry. The equivalent geometric data are pairwise squared distances and the centered diagonal. |
| [`PLDRAffine.fixedLength`](Challenge.lean#L60) | [`Proofs.Fiber`](Proofs/Fiber.lean#L25) | **Manuscript** · At fixed query length, a normalized observation identifies the Gram precisely when the centered query matrix has full row rank. The query factor itself need not be unique. |
| [`PLDRAffine.missingPair`](Challenge.lean#L68) | [`Proofs.Fiber`](Proofs/Fiber.lean#L33) | **Manuscript** · Two distinct zero gains give length-one queries with equal observations and squared distances zero and four. The paper assumes ε > 0. Lean allows all real ε and returns the shift on rows with zero denominator. |
| [`PLDRAffine.gainThreshold`](Challenge.lean#L76) | [`Proofs.Fiber`](Proofs/Fiber.lean#L41) | **Manuscript** · Distance identifiability for every length-one pair characterizes the allowed gain patterns. |
| [`PLDRAffine.longCollision`](Challenge.lean#L84) | [`Proofs.Fiber`](Proofs/Fiber.lean#L49) | **Manuscript** · At length at least the number of features, every query admits a different Gram at that same length and with the same observation. |
| [`PLDRAffine.residualInput`](Challenge.lean#L92) | [`Proofs.Fiber`](Proofs/Fiber.lean#L57) | **Manuscript** · All clauses of the information theorem, including both failures of the converse implications. |
| [`PLDRAffine.compatibleGrams`](Challenge.lean#L113) | [`Proofs.Fiber`](Proofs/Fiber.lean#L78) | **Manuscript** · With a positive floor and at most one missing gain, the fixed-length fiber consists of the Moore–Penrose completion plus a nonnegative constant offset. Full row rank of the centered query forces zero offset. |
| [`PLGAStability.gain_floor`](Challenge.lean#L181) | [`Proofs.Gain`](Proofs/Gain.lean#L52) | **Manuscript** · The gain lower bound permits one arbitrarily small or zero gain. |
| [`PLGAStability.unit_gain`](Challenge.lean#L186) | [`Proofs.Gain`](Proofs/Gain.lean#L86) | **Manuscript** · For unit gains the sharper factor is one. |
| [`PLGAStability.completion`](Challenge.lean#L189) | [`Proofs.Schur`](Proofs/Schur.lean#L124) | **Manuscript** · The original squared completion estimate uses 2 + 4τ² + τ⁴. |
| [`PLGAStability.sharp`](Challenge.lean#L194) | [`Proofs.Stability`](Proofs/Stability.lean#L32) | **Manuscript** · The bound with the least stretch on centered vectors. |
| [`PLGAStability.stability`](Challenge.lean#L204) | [`Proofs.Stability`](Proofs/Stability.lean#L53) | **Manuscript** · Equation (3.5) for every common lower margin and every lower bound on the second smallest absolute gain. |
| [`PLGAStability.certificate`](Challenge.lean#L213) | [`Proofs.Stability`](Proofs/Stability.lean#L70) | **Manuscript** · Full centered row rank gives a Schur certificate. |
| [`PLGAStability.unique`](Challenge.lean#L225) | [`Proofs.Amplification`](Proofs/Amplification.lean#L45) | **Manuscript** · Each positive parameter uniquely identifies the Gram at length one. |
| [`PLGAStability.inverse_square`](Challenge.lean#L230) | [`Proofs.Amplification`](Proofs/Amplification.lean#L76) | **Manuscript** · The scaled ratio tends to four for the two specified curves. |
| [`PLGAStability.margin_limit`](Challenge.lean#L235) | [`Proofs.Amplification`](Proofs/Amplification.lean#L97) | **Manuscript** · Each radial margin tends to one. |
| [`PLGAStability.factor_lt`](Challenge.lean#L244) | [`Proofs.Optimal`](Proofs/Optimal.lean#L35) | **Follow-up** · The new squared completion factor strictly improves the original estimate for every witness radius, including zero. |
| [`PLGAStability.optimal_completion`](Challenge.lean#L247) | [`Proofs.Optimal`](Proofs/Optimal.lean#L140) | **Follow-up** · The squared completion bound holds for two symmetric arrays with centered kernel witnesses. |
| [`PLGAStability.factor_le`](Challenge.lean#L252) | [`Proofs.Optimal`](Proofs/Optimal.lean#L261) | **Follow-up** · Any uniform squared completion factor on the displayed width-two rank-one family is at least the stated factor. |
| [`PLGAStability.improved`](Challenge.lean#L258) | [`Proofs.Optimal`](Proofs/Optimal.lean#L292) | **Follow-up** · The normalized inverse combines the squared completion factor with a positive row margin, normalization floor and least centered gain. |
