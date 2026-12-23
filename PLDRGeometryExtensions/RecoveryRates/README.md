# Bilinear recovery rates and separation of Gram extensions

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000043.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000043)

For rectangular matrix spaces over any field, minimum dimension expansion multiplies under tensor products. For bilinear recovery with equal input dimensions d > 0, a nonempty finite token alphabet and a common second map, zero expansion precludes recovery at every positive power. At positive expansion h the Nth root of the minimum label count tends to d/h. Over the integers h is the least expansion among prime reductions. Gram extensions with identical one-copy diagonal data and flattening ranks can have exponentially different costs. For the centered Gram interpolation at width 64, power 10 and t = 1/10, every exact real recovery using the minimum of 882 labels has an aggregate product of Euclidean site-map operator norms greater than 1,260,000,000.

**Burc Gokden** · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Selection](comparator.json) · [Metadata](formalization.yaml) · [Local checks](../README.md#local-checks)

The [finite prime argument](rates.md#a-finite-prime-test-for-one-integer-family) shows how two rational witnesses bound the exceptional primes for an entire integer family. It is a deduction from the proved bounds.

## What to check

First check what happens when expansion vanishes. In that case the feasible set is empty at every positive power. At positive expansion $h$ the minimum lies between $\lceil(d/h)^N\rceil$ and $\eta\lceil(2d^N+1)/h^N\rceil$ for $N\ge1$, with $\eta=1$ over fields and $\eta=2$ over the integers. Exact finite-power formulas require additional structure. The symmetric and reflected triangular extensions exhibit the distinction even though they agree on diagonal inputs at one copy. The finite exceptional set in the interpolation result may depend on the power.

## Mathematical guides

- [Recovery rates of bilinear tensors over fields and the integers](rates.md) · [Examples](examples/rates.py)
- [Exponential separation and instability of bilinear Gram extensions](separation.md) · [Examples](examples/separation.py)

## Scope of the selected results

Expansion multiplies for rectangular spaces. Recovery uses equal positive input dimensions, a common second map and a finite nonempty alphabet. Over the integers minimize over all prime reductions.

With $g>0$ and $N\ge1$, the label minimum lies between $\lceil(d/g)^N\rceil$ and $\eta\lceil(2d^N+1)/g^N\rceil$, where $\eta=1$ over a field and $2$ over the integers. The root limit is $d/g$. At $g=0$ recovery fails for every positive power. Neither the limit nor the finite prime argument determines coefficient growth.

## Reading order

1. **Expansion.** Start with `expansion_minimum` and `gamma_tensor`. The second-input subspace can mix copies. A filtration proves multiplicativity for rectangular slice families over any field.
2. **Recovery.** For equal input dimensions $d>0$, a common second map and a finite nonempty alphabet, use `zero_impossible` or `field_rate`. When $h>0$ and $N\ge1$, the lower bound is $\lceil(d/h)^N\rceil$ and the field upper bound is $\lceil(2d^N+1)/h^N\rceil$. Read `worst_prime` and `integer_rate` for integer coefficients. Use the least prime expansion and double the upper bound. Both root limits are $d/h$.
3. **Separation.** Compare `same_diagonal` and `three_ranks` at one copy with `generic` and `simultaneous` at higher powers. See the [aggregate norm bound](separation.md#aggregate-norm-bound-for-exact-recovery). The explicit rational argument in `tenth_power` and the site norm bound in `norm_example` answer different questions. The [full real path](separation.md#expansion-on-the-real-path) gives the root limit, including the reversed triangle.

## Proof index

Each statement link opens the independent Challenge. The adjacent link points to the module that proves it. The [source record](formalization.yaml) identifies the mathematical sources, extensions and AI contributions.

| Selected statement | Proof module | Scope |
| --- | --- | --- |
| [`PLGAInterpolation.triangular_entry`](Challenge.lean#L108) | [`Proofs.Interpolation`](Proofs/Interpolation.lean#L280) | **Follow-up** · The triangular weights implement reflection followed by right projection. |
| [`PLGASeparation.endpoint`](Challenge.lean#L177) | [`Proofs.Triangular`](Proofs/Triangular.lean#L124) | **Follow-up** · At every power the exact threshold for reflected upper-triangle recovery is width to the power N, both over the reals and with integral site maps. |
| [`PLGASeparation.endpoint64`](Challenge.lean#L183) | [`Proofs.Triangular`](Proofs/Triangular.lean#L148) | **Follow-up** · The two endpoints at centered width 64 and power 10 need 2^60 and 882 labels respectively. |
| [`PLGASeparation.three_ranks`](Challenge.lean#L188) | [`Proofs.Flattenings`](Proofs/Flattenings.lean#L132) | **Follow-up** · All three flattening ranks are constant along the entire real interpolation. |
| [`PLGASeparation.same_diagonal`](Challenge.lean#L195) | [`Proofs.Flattenings`](Proofs/Flattenings.lean#L147) | **Follow-up** · All parameters give identical diagonal evaluations at one copy. General word vectors can distinguish the tensor squares. |
| [`PLGASeparation.symmetry_iff`](Challenge.lean#L200) | [`Proofs.Flattenings`](Proofs/Flattenings.lean#L168) | **Follow-up** · Only the symmetric endpoint is exchange symmetric. |
| [`PLGASeparation.generic`](Challenge.lean#L204) | [`Proofs.Generic`](Proofs/Generic.lean#L120) | **Follow-up** · The fixed-power exceptional set is finite. |
| [`PLGASeparation.simultaneous`](Challenge.lean#L209) | [`Proofs.Generic`](Proofs/Generic.lean#L131) | **Follow-up** · A countable union of exceptional sets suffices for all powers. |
| [`PLGASeparation.instability`](Challenge.lean#L220) | [`Proofs.Instability`](Proofs/Instability.lean#L55) | **Follow-up** · For exact real recovery on the Gram path with $m$ labels and feature width $w$, let $R$ count length-$N$ feature words with fewer than $q$ nonzero letters. If $0<t\le 1$ and $mR<w^N$, then $\lVert B\rVert\sum_j\lVert A_j\rVert\lVert L_j\rVert\ge\sqrt{(w^N-mR)/(w^N-R)}\,(\sqrt{2}/t)^q$. All norms are Euclidean operator norms. |
| [`PLGASeparation.explicit`](Challenge.lean#L231) | [`Proofs.Instability`](Proofs/Instability.lean#L87) | **Follow-up** · The divisibility criterion gives the optimal budget at specified rational parameters. |
| [`PLGASeparation.tenth_power`](Challenge.lean#L236) | [`Proofs.Instability`](Proofs/Instability.lean#L99) | **Follow-up** · At parameter 0.1 the centered tenth power at width 64 needs exactly 882 labels. |
| [`PLGASeparation.norm_example`](Challenge.lean#L240) | [`Proofs.Instability`](Proofs/Instability.lean#L105) | **Follow-up** · At centered width 64, power 10 and t = 1/10, the cutoff q = 8 shows that the aggregate product of Euclidean site-map operator norms exceeds 1,260,000,000 for every exact real recovery with 882 labels. |
| [`PLGASeparation.approach`](Challenge.lean#L248) | [`Proofs.Instability`](Proofs/Instability.lean#L121) | **Follow-up** · A concrete sequence of parameters at width 64 approaches zero and works at all positive powers. |
| [`BilinearRates.expansion_minimum`](Challenge.lean#L462) | [`Proofs.ExamplesRates`](Proofs/ExamplesRates.lean#L77) | **Follow-up** · The minimum defining the expansion ratio is attained over the ground field. |
| [`BilinearRates.gamma_tensor`](Challenge.lean#L364) | [`Proofs.Multiply`](Proofs/Multiply.lean#L97) | **Follow-up** · Minimum expansion multiplies for rectangular spaces over any field, including unequal dimensions. |
| [`BilinearRates.gamma_power`](Challenge.lean#L368) | [`Proofs.RatesPower`](Proofs/RatesPower.lean#L79) | **Follow-up** · Expansion of the coefficient array on words equals the corresponding scalar power. |
| [`BilinearRates.recovery_bound`](Challenge.lean#L372) | [`Proofs.RateLower`](Proofs/RateLower.lean#L24) | **Follow-up** · Any restriction with one common second map satisfies the expansion inequality. |
| [`BilinearRates.power_lower`](Challenge.lean#L376) | [`Proofs.RateLower`](Proofs/RateLower.lean#L57) | **Follow-up** · The dimension lower bound permits arbitrary mixing of tokens. |
| [`BilinearRates.zero_impossible`](Challenge.lean#L381) | [`Proofs.RateLower`](Proofs/RateLower.lean#L65) | **Follow-up** · Zero expansion precludes recovery at every positive power. |
| [`BilinearRates.field_rate`](Challenge.lean#L393) | [`Proofs.RateLimit`](Proofs/RateLimit.lean#L73) | **Follow-up** · Every field has the stated finite bounds, an attained minimum and the sharp asymptotic rate. |
| [`BilinearRates.worst_prime`](Challenge.lean#L409) | [`Proofs.PrimeLower`](Proofs/PrimeLower.lean#L53) | **Follow-up** · The minimum over all prime reductions is attained. |
| [`BilinearRates.integral_lower`](Challenge.lean#L415) | [`Proofs.PrimeLower`](Proofs/PrimeLower.lean#L74) | **Follow-up** · An integral recovery must satisfy the worst-prime lower bound. |
| [`BilinearRates.star_zero`](Challenge.lean#L419) | [`Proofs.PrimeLower`](Proofs/PrimeLower.lean#L81) | **Follow-up** · Zero expansion at the worst prime precludes integer recovery. |
| [`BilinearRates.integral_system`](Challenge.lean#L425) | [`Proofs.IntegerRates`](Proofs/IntegerRates.lean#L14) | **Follow-up** · The combined integral test has a right inverse in the transposed convention. |
| [`BilinearRates.integer_rate`](Challenge.lean#L429) | [`Proofs.IntegerRates`](Proofs/IntegerRates.lean#L40) | **Follow-up** · At positive minimum expansion over prime reductions, the factor-two upper bound gives the sharp root limit over the integers for a finite nonempty token alphabet. |
| [`BilinearRates.polar_expansion`](Challenge.lean#L469) | [`Proofs.ExamplesRates`](Proofs/ExamplesRates.lean#L38) | **Follow-up** · Over the reals the symmetric polarization has expansion equal to output rank divided by width. |
| [`BilinearRates.triangular_expansion`](Challenge.lean#L473) | [`Proofs.ExamplesRates`](Proofs/ExamplesRates.lean#L64) | **Follow-up** · The reflected upper triangle has expansion one. |
