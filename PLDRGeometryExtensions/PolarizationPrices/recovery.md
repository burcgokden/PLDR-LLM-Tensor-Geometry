# Recovery from polarized Gram tensors with one shared index at every tensor power

For ordinary and right-centered real Gram polarizations at width d ≥ 3 with a nonempty finite token set, the minimum number of labels at every power N ≥ 0 is ⌈d^(2N)/r^N⌉, where r = d(d+1)/2 minus one in the centered case. The lower bound allows token mixing. A separate signed-permutation cover uses tensor powers of a fixed second map and attains the optimal asymptotic cost.

**Burc Gokden** · [Preprint v1](https://arxiv.org/abs/2612.25854v1) · [Theorem statements](Challenge.lean) · [Lean proofs](Proofs/Recovery.lean) · [Formalization metadata](formalization.yaml)

Start with [`PLGACover.allPowers`](Challenge.lean#L294). It gives the exact minimum, including one label at power zero. Here physical width $w$ corresponds to Lean's `Index d` with $w=d+2$. The signed-permutation cover has finite overhead. The intermediate ceiling-plus-one estimate is superseded by the exact theorem. The exceptional real proof lifts a nonzero binary minor. Integral splitting would require additional arithmetic information.

### Two orders of quantification

The exact result [`allPowers`](Challenge.lean#L294) allows the second map to depend on $N$ and permits every larger budget by padding. In [`recovery`](Challenge.lean#L171) a single second map is chosen first. Its tensor powers work at every $N$ with signed permutations at the first input, with finite overhead. The finite reduction [`finiteWindow`](Challenge.lean#L283) concerns the former question. [RealCore](../Shared/RealCore/) supplies the real theorem reused in cyclic observability, with arithmetic input from [SliceCore](../Shared/SliceCore/). See the [integer residual](../IntegralRecovery/integer.md#the-ten-label-construction) for the stronger splitting argument.

Fixing input two alone costs no extra labels. In the companion [identity construction](../IntegralRecovery/integer.md#identity-at-the-second-input), integral maps attain the ceiling on the rational coefficients with input two unchanged. Extending scalars gives the same identity over the reals. This deduction uses the companion result. The quantifiers of `allPowers` alone permit a different second map at each power.

The structured cover also restricts **input one**. Its list of signed permutations and common output map precede the token choice. The necessity of the logarithmic overhead within that class remains open.

## Mathematical question

The shared label is available at only two of the three sites. The construction fixes the
second-site matrix before choosing a power, and its exponential cost matches a converse
that even permits joint input preprocessing. This gives a concrete family for studying
which tensor restrictions can be implemented using one shared index.

For a projection $P$, the source operation has coefficients of
$(X^\top Y+Y^\top X)P/2$. The target has coefficients of $X^\top Y$.
The conversion acts on the input and output coordinates of these bilinear maps.
It does not invert a symmetric matrix observed at one input pair.

For the cover only, use $d$ for the physical width $w$ above. Write $d=|\mathrm{Option}\ K|$, with one distinguished coordinate, and take
$P=I$ or $P=I-\mathbf{1}\mathbf{1}^\top/d$. Put $r=\binom{d+1}{2}$ in the first case
and subtract one in the second. For power $N$, any admissible label count $m$ satisfies
$m r^N\ge d^{2N}$. The list constructed in the proof has length

$$
\left\lceil (1+\ln(d^{2N}))(d^2/r)^N \right\rceil .
$$

The logarithm here is natural. The list can repeat signed permutations.
The second site uses the same $B^{\otimes N}$ for every label. One output map
works for every finite token identity. In the converse, a nonempty token type
prevents the target from vanishing.

The symmetric image has at most one coordinate per unordered pair. Centering
forces its sum to vanish, so one diagonal entry can be dropped. To see equality
at every power, an explicit projector factors through the transformed slices.
Its partial trace is scalar, and its trace recovers its rank. Averaging signed
permutations gives a translate that decreases the uncovered dimension by a fixed
fraction. A right inverse of the resulting concatenation supplies the output map.

The minimum in the rate statement ranges over **all** separate real input
matrices and an output matrix with the prescribed label placement. Their
dimensions allow mixing the token and feature coordinates within each input.
Existence follows from the cover. Taking base-two logarithms and dividing by
$N$ makes the linear overhead vanish, giving $\log_2(d^2/r)$. For $d=64$ the
one-copy cover gives 19 labels for either projection. The separate one-copy
construction uses just two.

## Exact minimum over unrestricted site maps

For $d\ge3$ and either polarization, **allPowers** proves the threshold $\lceil d^{2N}/r^N\rceil$ even at $N=0$. A single token already forces output rank $d^{2N}$, while $m$ labels supply at most $m r^N$. The finite window, characteristic-zero spanning argument and padding attain this obstruction. At width 64 and power 10 the counts are 877 ordinary and 882 centered.

The exact construction shares arithmetic lemmas with the [integral recovery proof](../IntegralRecovery/) and bypasses its final theorem. At centered width four and power four, full rank modulo two suffices for the real argument. The integer theorem needs a separate integral right inverse. The fixed-second-map signed-permutation list above establishes a rate and may use more labels.

## The finite range

[Windows.lean](../Shared/SliceCore/Windows.lean) supplies integral surjections outside the centered fourth power at width four. For that case [Sound.lean](../Shared/RealCore/Binary/Sound.lean) proves that the packed checks yield a right inverse over the field of two elements. [Rows.lean](../Shared/RealCore/Binary/Rows.lean) supplies the checked data. The composite has nonzero determinant over the integers, so inverting over the rationals and transferring to real site maps gives ten labels. The output cut proves optimality.

## Scope and mathematical sources

[AllPowers.lean](../Shared/RealCore/Square/AllPowers.lean) proves the exact finite equality of Corollary 6.5. The result covers every tensor power, both forms, every feature width of at least three and any nonempty finite token alphabet.

The proof uses integral and binary constructions for a finite range. Outside this range, [JointKernel.lean](../Shared/SliceCore/Square/JointKernel.lean) gives simultaneous rank maxima and bounds on the dimension of a space of slices. [LowRank.lean](../Shared/SliceCore/Square/LowRank.lean) proves that a set of pivot positions and a short record of entries determine each low-rank slice. [Parameters.lean](../Shared/RealCore/Square/Parameters.lean) gives a second bound by choosing rational free coordinates while preserving maximum joint rank. [Budget.lean](../Shared/RealCore/Square/Budget.lean) uses the smaller bound to exclude nonzero annihilators of a generic system. An integer specialization preserves a nonzero determinant. The inverse over the rationals transfers to real input and output maps.

The [shared integral modules](../Shared/SliceCore/) provide the integer construction. [ScalarExtension.lean](../Shared/RealCore/ScalarExtension.lean) proves that an arbitrary integer site solution transfers to this real wire convention, even when the matrices mix tokens. It transports both the input alphabet and the output word of pairs, then packs the label into input one and the output.

[FiniteMinimum.lean](../Shared/RealCore/FiniteMinimum.lean) bounds the actual minimum over separate real maps. Here the natural parameter $d$ denotes width minus two. The bounds for width $w=d+2$ are $M_N$ and $M_N+1$, where $M_N=\lceil(w^2/r)^N\rceil$. See [Regions.lean](../Shared/SliceCore/Regions.lean) for the exact range. The test is sufficient. Its failure gives no lower bound larger than $M_N$.

[RationalBlocks.lean](../Shared/RealCore/RationalBlocks.lean) proves a second sufficient test. Write $N=i+j$, $r=w(w+1)/2-c$, $t=w(w-2c)/(2r)$ for $c=0,1$. For some intermediate integer $k$ require
$$
kw^i \le M_N r^i,\quad w^i \le kt,\quad
w^N w^j \le kr^j,\quad w^j \le w^N t .
$$
The [large-prime argument](../Shared/RealCore/LargePrime.lean) gives each block a nonzero integer compression determinant. For a block of word dimension $n$, count pairs consisting of a tuple and an annihilator of any rank, including rank zero. A failed tuple admits the whole line of multiples of a nonzero annihilator. Over a field of prime size $p>4(n+1)$, the average number of annihilators is at most $4(n+1)<p$. A successful tuple exists even without the extra four rows in the integral sieve hypotheses. Inverting both compressions over the rationals and composing the two maps keeps the intermediate index internal to input one. The proof extends the resulting identity to arbitrary real token and feature maps. For centered width 3 at power 12, taking $i=7$, $j=5$ and $k=41326$ attains the minimum of 1157 labels. The integral construction for this width and power is also covered by the integral window theorem.

The mathematical source is Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1), Section 6.4, Corollary 6.5 and the slice ranks in Theorem 6.4.
The balancing question is related to prescribing marginals in tensor scaling [Bürgisser et
al., 2018](https://arxiv.org/abs/1804.04739). The concatenation is related to rectangular
blow-ups [Derksen and Makam, Definition 1.5](https://arxiv.org/abs/1606.06701). The fixed
second action and the explicitly charged shared index are part of the problem here.

The Lean 4.19 development of signed averaging, greedy coverage, slice projectors, one-copy
recovery and token restoration supplies the construction.
The new rank proof counts unordered pairs, removes one coordinate in the centered case and
uses the trace of a balanced projection for the reverse inequality. It gives a dimension
bound with no unknown matrix ranks. A separate argument takes the minimum over local maps
and proves its exact asymptotic rate.

The [original Lean release](https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry/tree/423284acdc9763b8d3bf08ec21499f97377474fa) is pinned for attribution. All substantive Lean code for this entry is in this repository. The project builds independently of that release.

[Return to the project and proof index](README.md)
