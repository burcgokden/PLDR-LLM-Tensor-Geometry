# Euclidean prices of ordinary and centered polarized Gram tensors

[`centered_optimum`](Challenge.lean) solves the support optimization. Given a price satisfying the local laws, `centered_price` converts that maximum to a lower bound. The exact price on the full plane remains open. The source is Section 6.3, Proposition 6.2, Lemma 6.3 and Theorem 6.4 of [the manuscript](https://arxiv.org/abs/2612.25854v1).

## Optimization and calibration

**The support law.** At width $w=d+2\ge3$ omit the distinguished loop $(0,0)$. Give every oriented pair incident to zero probability $1/(w^2-1)$, each other off-diagonal pair $1/[w(w+1)]$ and each allowed loop $2/[w(w+1)]$. The product of the three marginal probabilities is constant on supported triples. Averaging its logarithm shows that the gap from the maximum of half the sum of marginal entropies is $\tfrac12\sum_i D(p_i\Vert p_i^*)$ in nats, where $p_i^*$ are these optimal marginals. Equality fixes the marginals. The joint law can still vary. At width four add $1/40$ along the cycle $1\to2\to3\to1$ and subtract it along the reverse cycle.

**The conditional inequality.** Supply a local `Price` with three half weights, unit equilateral calibration, power scaling, selection, diagonal calibration, wire attachment on nonzero tensors and monotonicity under local maps. Restoring the wire on $s>0$ tokens and converting from nats to bits gives the centered lower bound
$$
\log_2 s+\log_2(w^2-1)+\tfrac12\log_2((w+1)/(2w)).
$$
This strictly exceeds the recovery bound $\log_2(sr_c)$ for $r_c=w(w+1)/2-1$. A system on the [whole Euclidean plane](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) must also be consistent across configurations.

## Proof guide

Hash, Matching, Prices, Balance, Orbit and Entropy derive the tight-support bound using finite-field hashing, Mathlib’s Behrend bound, collision counts and regular support orbits. PairLaw, UniformLaw and Optimal compute the laws. FeaturePrice constructs the rational extraction and output map from matrix units. PolarPrice converts to bits. The flattening proof uses a coordinate filtration for elimination. Permutation classes of pivot words isolate leading coefficients in tensor powers. Their entropy bound requires no continuity assumption. Rotation transports the price system with the sites.

## What is sharp for a local price?

The following interpretation uses external mathematics. On the complexification of a nonzero tensor set $H_*=\tfrac32\ln F^\theta$ for the quantum functional with equal singleton weights. Set $H_*(0)=0$. The restriction and product properties, support bound and comparison with the lower functional come from Christandl, Vrana and Zuiddam, [Corollary 3.31](https://arxiv.org/pdf/1709.07851#page=27), [Theorem 3.34](https://arxiv.org/pdf/1709.07851#page=28) and [Theorem 4.20](https://arxiv.org/pdf/1709.07851#page=39). A size-$n$ diagonal costs $\tfrac32\ln n$ and a two-site wire costs $\ln n$. In a basis with the all-ones direction distinguished, the centered support omits that loop. Its support upper estimate matches the calibrated lower bound, with $\ln s$ added for the token wire.

This gives a local instance achieving the lower endpoint. Half the sum of the log flattening ranks, with zero ranks replaced by one, supplies another local price. Ranks are monotone under local maps and selections, multiply on products and take the full diagonal size on a nonzero diagonal. Attaching a wire to a nonzero tensor multiplies the two incident ranks by the wire dimension. At $w=3,s=1$ the two values in bits are $\log_2(8\sqrt{2/3})$ and $\log_2(3\sqrt5)$ respectively. The selected Lean results assume the local laws. They leave construction of these instances and global consistency across the price plane outside the proof list.

[Return to the project and proof index](README.md)
