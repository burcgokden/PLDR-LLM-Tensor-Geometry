# Recovery rates of bilinear tensors over fields and the integers

For equal positive input dimensions d, a nonempty finite token alphabet and a common second map, let g be the least expansion of a nonzero second-input subspace over the field, or the minimum across all prime reductions for an integer tensor. If g = 0 no label budget recovers any positive power. If g > 0 the minimum is attained and its Nth root tends to d/g. Expansion is multiplicative for rectangular families over arbitrary fields.

This project extends the recovery problem in Section 6 and Appendix C of Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1).

## Zero expansion and positive rates

Start with [`zero_impossible`](Challenge.lean#L381) and [`star_zero`](Challenge.lean#L419). At zero expansion there is no feasible positive power, so the natural infimum of an empty set gives no operational budget. The definition `feasible` uses token words $T^N$. The filtration in [`gamma_tensor`](Challenge.lean#L364) treats arbitrary subspaces, including those that do not factor across copies. For positive expansion, [`field_rate`](Challenge.lean#L393) and [`integer_rate`](Challenge.lean#L429) turn the finite bounds below into a limit for the $N$th root. The integral rate uses [`worst_prime`](Challenge.lean#L409). One set of integer coefficients must work at every prime.

Let $\mathcal S$ span the first-input slices. Minimize $\dim(\mathcal S U)/\dim U$ over nonzero second-input subspaces. For integers minimize again over prime reductions. Only finitely many dimension ratios occur. Zero expansion kills some nonzero direction and rules out every positive power. In particular an empty feasible set cannot define an operational minimum. With $g>0$, $N\ge1$, equal positive input dimensions $d$ and a finite nonempty token alphabet, the attained minimum satisfies
$$
\lceil(d/g)^N\rceil\le M_N\le\eta\lceil(2d^N+1)/g^N\rceil,\qquad
\eta=1\ \text{over fields},\quad\eta=2\ \text{over integers}.
$$
The real polarizations and triangular endpoint give $g=r_c/d$ and $g=1$ respectively. The integer method uses one successful block modulo two and one further block patched at prime divisors of a nonzero maximal minor. Applying it to rational polarizations first requires integral extraction. The symmetric example uses [integer recovery](../Shared/SliceCore/IntegralSolution.lean).

Before transposition the test has the form $\sum_a X_a\otimes F_a$ with $m\times d$ matrices $X_a$. Its row count costs labels and its input width is fixed. Compare [Derksen and Makam, Definition 1.5](https://arxiv.org/pdf/1606.06701#page=2). [Li, Qiao, Wang and Duan, Lemma 16](https://arxiv.org/pdf/1612.06491#page=12) treat square complex spaces at the no-shrinking threshold. Here the full ratio multiplies for rectangular families over arbitrary fields. [Iwamasa](https://arxiv.org/abs/2611.31963v2) studies square blow-ups subject to coefficient-rank bounds. These tests require full column rank over the actual field or a single integral splitting. Exact finite minima for general maps and coefficient-size bounds remain open.

For positive integers $a,b$, the full $b\times a$ matrix space maps every nonzero subspace onto a spanning family in dimension $b$. Its expansion is $b/a$. By `gamma_tensor`, $\gamma\ge a/b$ exactly when tensoring with that full space leaves no subspace whose image span has smaller dimension. See [Franks, Soma and Goemans](https://arxiv.org/abs/2207.08311) for shrunk subspaces. Here the input width stays fixed, the number of labels is the budget and an integer solution must split over the integers.

Theorem C.1 supplies the symmetric endpoint in [generic_det](Proofs/Generic.lean#L83). The expansion proof uses a separate filtration for arbitrary subspaces. The [separation construction](separation.md) gives a triangular limit and a width-64 example. Its norm bound concerns the site maps, independently of any trained model.

## Proof guide

The definitions in RateDefs use coordinates on finite free spaces. A tensor is the family of matrices obtained by fixing each first-input basis vector. The outputs submodule is the sum of the images of the restricted second input. The recovers identity is imposed on every basis vector of the first input. Thus it allows all linear site maps and arbitrary mixing of token words. The two input dimensions are equal in the rate theorem. A positive power and a nonempty finite token alphabet are allowed throughout.

The polar examples are over the reals and use width d+2. The integral theorem starts with integer coefficients. Applying it directly to the rational polarizations would require a separate integral extraction. Exact finite-power equality in general and effective bounds on coefficient sizes remain outside this result.

## Proof dependencies

* RankTools and Expansion prove the matrix factorization, rank and minimum lemmas. Multiply uses a coordinate filtration for each factor and product subspaces for attainment.
* RatesPower and RateLower use a preimage under the common second map. Its dimension is at least the dimension of the minimizing space. This gives the lower bound without a separate invertibility assumption.
* System converts a matrix splitting into site maps. FiniteRates counts rank strata and sums the strict finite geometric bound, including the two-element field. Chart and Parametrize solve for pivot coordinates by the adjugate and use polynomial dependence in fewer variables. InfiniteRates avoids their finite union over any infinite field, including positive characteristic.
* PrimeLower and IntegralPatch select an actual maximal minor after lifting a solution at two. The Chinese remainder theorem handles all prime divisors of that minor. LocalGlobal gives one integer inverse. RateLimit and IntegerRates take roots using an explicit constant-factor estimate.
* FlattenRates and ExamplesRates identify the coefficient conventions and compare with independently proved all-power thresholds. The imported integer, interpolation and triangular proofs are included in this repository. No external Lean project is needed.

## A field-dependent finite budget

Take $x,y\in K^2$ and $F(x,y)=(x_1 y,2x_2 y)$. For every nonzero subspace $U$ the slice images span $U\oplus U$ over the rationals. Division by two recovers the second block, so one label suffices at every power. Modulo two only $U\oplus0$ survives. The worst expansion is one and the integral lower bound is $2^N$. For the upper bound, send each first-input word through the all-first slice with its own label and route the resulting second-input vector to that word's output block. The [finite check](examples/rates.py) exercises powers one through seven.

For context, [Li, Qiao, Wang and Duan, Lemma 16](https://arxiv.org/pdf/1612.06491#page=12) treats square complex matrix spaces without shrinking. Here `gamma_tensor` applies to rectangular spaces over any field and controls arbitrary subspaces of a tensor product. The integral argument takes an attained minimum over primes. Lifting one block leaves exceptions among the divisors of a nonzero minor. A second block handles those exceptions simultaneously. This gives an asymptotic rate without a bound on coefficient sizes.

## A finite prime test for one integer family

**Analytic deduction.** The Lean theorem `worst_prime` establishes existence. The stopping argument below would also need an implemented search and a correctness proof to give a verified algorithm.

The following mathematical deduction uses `power_lower` and `field_rate`. It supplies a terminating search on paper. No Lean implementation of that search is assumed.

Let both input dimensions be $d>0$ and the output dimension be $\ell$. Over a field $K$, write $\gamma_K$ for the minimum dimension of the span of all slice images of $U$, divided by $\dim U$, over nonzero second-input subspaces. Its value belongs to the finite ordered set of distinct ratios $j/k$ with $0\le j\le\ell$ and $1\le k\le d$. Testing a line gives $\gamma_K\le d$.

**Certifying a trial value.** For a positive trial $g\le d$ let $h$ be its predecessor. Give a rational basis with identity pivot rows for a subspace of ratio $g$. Also give a rational recovery using a singleton token, a common second map, $N\ge1$ and $m$ labels with $mh^N<d^N$. The subspace bounds $\gamma_{\mathbb Q}$ above by $g$. Recovery forces $d^N\le m\gamma_{\mathbb Q}^N$, hence $\gamma_{\mathbb Q}>h$. Discreteness gives equality with $g$. For zero, only a nonzero subspace with zero image is needed.

**Why enumeration terminates.** For each positive trial choose $N\ge1$ with $4(h/g)^N<1$. At the true positive value the field bound gives $M_N\le\lceil(2d^N+1)/g^N\rceil\le4(d/g)^N$, including $h=0$. Enumerate rational pivot bases and site matrices fairly across trials, increasing the numerator and denominator limits together. It suffices to try $1\le m\le\lfloor4(d/g)^N\rfloor$ satisfying the strict test. Check ranks and identities exactly. The true trial eventually succeeds. This supplies no useful coefficient bound.

**Reduction.** Exclude primes dividing any denominator in the two witnesses. Elsewhere the pivot rows preserve dimension, vanishing image minors preserve the upper bound and the recovery identity preserves the strict lower test. The zero case uses just the upper bound. Thus $\gamma_p=\gamma_{\mathbb Q}$ outside a computable finite set. Enumerate subspaces over the excluded prime fields and take the least value together with $\gamma_{\mathbb Q}$. For the family above, $g=2$, $h=3/2$ and $m=N=1$ already certify the rational value. The inverse uses $1/2$ and the expansion drops to one at two. Exact finite label budgets for general families remain a separate problem.

[Return to the project and proof index](README.md)
