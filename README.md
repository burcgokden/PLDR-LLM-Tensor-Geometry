# Tensor Restriction and Next-Token Response in Power Law Graph Attention

[![Palomar](https://data.palomar-registry.org/badges/repo/burcgokden/pldr-llm-tensor-geometry.svg)](https://palomar-registry.org/?repo=burcgokden/pldr-llm-tensor-geometry)

[arXiv:2612.25854](https://arxiv.org/abs/2612.25854) · [Citation](#citation) · [Checkpoint data and reproduction](pilot/README.md) · [Numerical controls](NUMERICAL_CONTROLS.md) · [Formal checks](PLDRGeometry.lean)

This repository contains Lean proofs of selected results, research code and data for the preprint. [Version 1](https://arxiv.org/abs/2612.25854v1) cites [commit `423284a`](https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry/tree/423284acdc9763b8d3bf08ec21499f97377474fa).

## Two independent Lean developments

| Scope | Start here | Checks |
| --- | --- | --- |
| Results mapped in Appendix E | [Manuscript guide](PLDRGeometry/README.md) and [proof map](correspondence.json) | [Rebuild and audit](#check-the-formal-correspondence) |
| Expanded proofs of manuscript results and follow-ups | [Six registered projects](PLDRGeometryExtensions/README.md) and [shared libraries](PLDRGeometryExtensions/Shared/) | [Check an extension](PLDRGeometryExtensions/README.md#local-checks) |

Both developments use Lean and Mathlib 4.37.0. The root Lake project builds the manuscript library alone. The six nested projects have independent Lake manifests and select 169 distinct statements for comparison. Their scope overlaps the 221 named theorems in the manuscript map. These counts should not be added. For $a>0$ and $N\ge1$, the [fixed-grid zero-loss criterion](PLDRGeometryExtensions/IntegralRecovery/Proofs/ZeroLoss.lean#L38), for example, uses the exact integral construction developed after the paper.

For a joint import of the real and integral all-powers results, use `RealCore.Square.AllPowers` and `SliceCore.IntegralSolution` in `Shared`. Keep `PLDRGeometry` in its own Lake environment. The [import map](PLDRGeometryExtensions/Shared/README.md#import-map) lists overlapping declarations and a check for both supported import orders.

For the original Lean and Mathlib 4.19.0 environment, use the immutable commit cited in [Appendix E](https://arxiv.org/pdf/2612.25854v1#page=111). From a local clone you can reproduce that code in a separate directory.

```sh
git worktree add --detach ../pldr-manuscript-v1 423284acdc9763b8d3bf08ec21499f97377474fa
(cd ../pldr-manuscript-v1 && ./check-lean.sh && python3 verify_correspondence.py)
```

## What reaches the next token?

Power Law Graph Attention (PLGA) computes a Gram matrix $D=Q^{\mathsf T}Q$ of the rotated queries. It describes inner products between feature columns and contracts a token index. The article connects this calculation to OpenAI’s Euclidean and arithmetic tensor geometries.

In one final-layer head, index the rows of $Q_{\rm earlier}$ by distinct, independently perturbable earlier slots, excluding the endpoint. Hold the last query, all keys and values, incoming residuals and other heads fixed. Adding $UZ$ to these rotated queries with $U^{\mathsf T}U=I$ and $Q_{\rm earlier}^{\mathsf T}U=0$ changes the Gram by $Z^{\mathsf T}Z$. Under the [response hypotheses](PLDRGeometryExtensions/CyclicObservability/observability.md#from-native-gram-changes-to-log-odds), half the mixed second derivative of the centered final logits is the centered polarization followed by a linear decoder map. The rank of that map determines whether the entire coefficient tensor can be recovered.

| Question | Result | Where to look |
| --- | --- | --- |
| What survives row normalization? | Under the gain and floor hypotheses the Gram is visible up to a common constant. Full row rank of the feature-centered query decides uniqueness at fixed length. | Section 3 |
| Which directions affect predictions? | At $d\ge3$, the linear panel needs $\lfloor d/2\rfloor+1$ calls of $d$ coordinates. The [decoder layouts and hypotheses](PLDRGeometryExtensions/CyclicObservability/observability.md#layouts-and-implementation) specify the analytic families, free query bias and distinct rotary nodes. Frames count enumerated query rows. For decoder edits the ordered positions must be distinct, independently editable and earlier than the endpoint. At $d=64$ the anchor with padding parameter $h=2$ and frame size $r=2$ uses 33 calls of 67 positions each untied, or 99 positions at the final tied endpoint. Recompute each prefix before score masking. Reuse at model width and vocabulary 64 also needs the rotation composition and offset conditions of Theorem 4.3. Generic visibility gives no conditioning guarantee at trained weights. | Section 4 |
| Does row collapse imply one operator for all contexts? | The common row can still depend on context. A reversible coefficient change can reverse a key preference. | Sections 5 and 7 |
| What does recovery cost? | For the regrouped $N$-fold tensor power of the full product $X^{\mathsf T}Y$, width $d\ge3$ and at least two contracted rows, the minimum shared dimension on the first-input to output edge is $\lceil(d^2/r)^N\rceil$. The output rank $r$ is $d(d+1)/2$ for ordinary polarization and one less for row centering. | Section 6 and Appendix B |
| What changes under masking or integral constraints? | The price on a line is exact when the output lies between the inputs. For a positive output weight, the component label closes the norm gap exactly when every connected component containing an edge is complete bipartite. At zero output weight the bounds agree for every mask. On a connected nine-edge mask two labels attain the largest saving over all finite stochastic common descriptions. Deterministic partitions of long edge words can approach that saving per edge. For uniform causal edges the weighted prefix inequality gives the hypercontractivity ribbon point $(2/3,2/3)$. On the unit equilateral triangle a finite common label is optimal exactly when independent of the edge word. A deterministic minimizer is constant on the support. The unrestricted tensor rates for these two masks remain open. Integer site matrices on the rational coefficient tensor attain the ceiling at every power. A real decoder inverse need not preserve a lattice. A distortion law describes smaller budgets on the specified grids. | Appendices A and C |
| What was measured? | Five 110M-parameter models, 14 final-layer heads each and two panels of 64 WikiText-2 prefixes of 128 tokens each. Absolute sensitivities differed widely. | Section 9 and [per-head data](pilot/heads_summary.csv) |

Fitting and testing used 64 prefixes each, all of length 128. We selected a symmetric input direction per head on validation, restricting its columns to a plane. With a fresh output vector on each test prefix, the binary64 fits retained a median **87.21%** of squared centered-logit derivative energy across 70 heads in five models. The equal-call median was **86.78%**. Fixing the output at its validation mean gave **−0.44%** median gain against zero. A full map fixed at its validation mean gave **−0.64%**, with negative gains on 52 heads. The test-fitted mean output gave **2.13%** at the same input direction. In the local KL metric, 69 of 70 heads retained more than half with a fresh output.

For an exact rank-two matrix $W$, the bilinear coefficient $I_2\otimes W$ has rank four and costs two bits for a nonzero output at unit input separation. The [archived binary64 matrices](pilot/directions64.npy) and their exact symmetric quotient projections all have rank 64. For each fit the [integer checks](pilot/README.md#exact-ranks-and-nearby-directions) verify a centered unit matrix of exact rank two within $2\cdot 10^{-15}$ in Frobenius norm up to sign. Ranks and prices in the pilot describe the exact constructions. Energy estimates use floating-point arithmetic. Retention is undefined for a zero response map. It is zero when the map is nonzero but sends the fitted direction to zero. The fixed-map bound in (D.6) applies to the projected tangent. The [pilot guide](pilot/README.md#exact-ranks-and-nearby-directions) distinguishes it from direct differentiation on a dense array.

[Predicting each output from its prefix](pilot/prefix_models.csv) using validation means of the operator and its directional derivative gave **86.37%** median gain against zero. We recompute attention and differentiate the suffix on each prefix. In model 1, the median across heads was **79.85%** and the gain after pooling by energy was **39.42%**. Two heads carried **86.15%** of that model’s energy. Under a [single Gaussian perturbation](pilot/prefix_heads.csv) with two probe rows, the native outputs gave **86.91%** median gain. Section 9 describes the baseline and the dependence on the probe distribution.

[Scale bounds](pilot/prefix_scales.csv) use test responses. Fitting one constant per head raised model 1's primary pooled gain by just 0.26 percentage points. [One-row corrections](pilot/README.md#one-fresh-row-of-the-gram) select a row on validation and update the tangent at each call. The variation rule improved 60 of 70 primary head gains, while model 1's pooled gain fell by 0.045 points. These are exploratory comparisons.

[Updating one readout derivative entry per head](pilot/README.md#one-entry-of-the-readout-derivative) increased model 1's primary pooled gain from **39.42% to 83.91%**. The pool across all 70 heads gives the same rounded figures because model 1 carries 0.999999999419 of total energy. On the original denominator its heads 4 and 1 add 41.13930 and 3.34926 percentage points. Removing both and recomputing the denominator leaves a change of −0.00280 points. The median across heads moved by less than 0.004 points. This is a post hoc test on the same prefixes. The rule was devised after observing the pooled loss and its coordinates were selected on validation.

The 64 calls per split come from 59 validation and 58 test articles. Calls and heads are dependent. After retrospective scaling by $\sqrt{128/L}$, the mean and one-entry rules respectively lost to zero on [49 and 40 of 4,480 head–call pairs](pilot/README.md#individual-calls-after-scaling) at 512 tokens, despite positive gains for all heads in aggregate. At 1,024 tokens the counts were 235 and 233.

[Varying the prefix length](pilot/README.md#calibration-length-and-test-length) separates retaining a direction from predicting its output. At the same 64 targets, each call restarted rotary positions at zero. The last input position changed from 127 to 511. At 512 tokens median native retention was **88.69%**. Without rescaling the 128-token tangent, the mean rule lost to zero on **69 of 70 heads** and the post hoc one-entry update on **all 70**, with median gains of **−72.05%** and **−71.81%**. A post hoc check halving each prediction on the same calls gave positive gains on all 70 heads under both rules, with medians of **84.65%** and **85.47%**. Recalibrating on 512-token validation prefixes with the same directions gave **88.07%** and **88.25%**, respectively. With 128-token calibration and the post hoc multiplier $\sqrt{128/L}$, both rules lost to zero on **3 of 70 heads at 1,024 tokens**. Median gain was **77.05%** for each rule and the worst was **−126.08%**. The [25 paired comparisons](pilot/length_summary.csv) and [scale diagnostic](pilot/length_scales.csv) reuse targets and checkpoints and concern local derivatives only.

[Refitting and testing on one call per article](pilot/article_panels.csv) gave a median of **87.34%** and a minimum of **51.11%**. Each call excludes its own target. Four validation articles and one test article have a later prefix containing an earlier target position. No next-token labels enter the fit.

The [support bounds](pilot/README.md#one-price-for-the-whole-tensor) compare the two-bit rank-two response with any tensor priced strictly below two bits on the unit equilateral triangle. The smallest estimated margins are 1.3832 percentage points on the original panel and 0.0497 after reducing both panels. These binary64 diagnostics have no interval certification. A separate [integer certificate](pilot/README.md#frozen-row-certificate) for model 3, head 1 establishes gaps above 0.529 and 3.830 points for nearby exact directions on the 59/58 and 64/64 panels. Its scope begins with the stored derivative rows.

The separation depends on the prefixes. Keeping the 64-call validation fit and taking each of [eight sampled offsets](pilot/offset_summary.csv) in turn gives head medians of **86.92% to 87.71%**. On the eighth panel in model 3, head 5, a [rank-three tensor fitted on test](pilot/witness_summary.csv) retains **47.51%**, above the transferred direction's **46.92%**. Refitting on the earliest sampled call in each of 59 validation articles gives **48.67%** against that same competitor on the original panel. [Changing one target](pilot/replacements.csv) without changing any input coefficient gives 43.86% and 45.79% for the two validation directions and 48.29% for the cheaper tensor. Each prefix still supplies its own output. The [validation-selected comparison](pilot/README.md#choosing-both-inputs-on-validation) also tests the sensitivity to a common panel.

The [75 finite substitutions](pilot/interventions.csv) measure changes to vocabulary logits and probabilities. All five joint changes cleared the binary64 screen. In model 5, 10 of 14 single-head RMS estimates and 12 of 14 mean total variations were unresolved in binary64. Both [binary32 paths](pilot/precision32.csv) gave zero joint change on all 64 calls of model 5. Appendix D describes the arithmetic and the limits of these comparisons.

Section 10 proposes testing whether width reduces held-out mean squared prediction error for the change in centered attention scores from using a mean cache. It specifies two precision checks and paired prompt exclusions. Screen raw inputs before fitting each cache. Withhold failed fits and dependent contrasts. Each recalibration draw retests the full assessment list, including previously excluded sources. Its synthetic examples show how changing a ridge penalty can give a gain even when the width predictor disappears on refit. With width retained, rounding two nearly equal losses can reverse the sign of the gain. [Exact paired validation](ridge_reference.py) on the stored inputs resolves this example. No model ranking, speedup or training effect follows from this pilot.

## Reproduce the numerical checks

The synthetic examples and mask tests use NumPy. The small response witness also uses SciPy. The short integer checks use the standard library. Full determinant reconstruction requires NumPy and a C++17 compiler. The runs used Python 3.14.6, NumPy 2.5.2 and SciPy 1.18.1. Keep assertions enabled. A single BLAS thread helps reproduce last-bit examples.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 verify_examples.py
python3 check_response.py
python3 check_reuse.py
python3 check_masks.py
python3 check_causal.py
python3 bridge_optimum.py
python3 check_proofs.py
python3 check_integral.py
python3 check_all_widths.py
cc -std=c11 -O3 direct_ranks.c -o direct_ranks
./direct_ranks
c++ -std=c++17 -O3 integer_minors.cpp -o integer_minors
python3 check_modular.py ./integer_minors
python3 -O check_modular.py ./integer_minors
python3 -OO check_modular.py ./integer_minors
python3 -m unittest test_certificates
python3 integer_minors.py ./integer_minors --workers 4
python3 integer_blocks.py ./integer_minors --workers 4
```

- [Synthetic examples](verify_examples.py) use [the fixed inputs](examples.json) and [width controls](width_controls.py). The [score reference](score_reference.py) evaluates squared outcomes exactly for stored binary64 inputs, checks residuals at the returned cache and tests overflow and cancellation. The controls include reciprocal query and key scalings, cutoff changes under new units, exact pair energies under permutation, near-constant columns, a two-query cancellation test and a cache with a discarded singular direction. See [the numerical guide](NUMERICAL_CONTROLS.md) for conventions and limitations.
- [The small decoder](check_response.py) checks the mixed difference of log probabilities, the frozen control, covariance, shorter panels and two placements of a tied readout. It also tests cyclic panels up to width 64, giving rank 2,079 in 33 calls and 2,048 in 32. For the tied nested prefixes, the ranks at widths 4, 6, 8, 12 and 16 are 9, 20, 35, 77 and 135. At odd widths 3 through 15 both constructions give ranks 5, 14, 27, 44, 65, 90 and 119 in two through eight calls. The signed probes at model width $2d$ cover both parities and both readouts through $d=64$. [Mask controls](check_masks.py) test the component criterion on all 511 nonempty 3 × 3 masks, construct the three cut matrices, test cancellation and compare all 21,147 partitions of the bridge mask with a stochastic label using exact integer products and a separate bound by class size. The best deterministic saving on individual edges is 0.18944 bits and splitting the bridge fairly saves 0.23332 bits. A deterministic assignment of the 81 ordered pairs saves 0.19190523 bits per edge. The [exact certificate](bridge_optimum.py) proves optimality of a two-label law in this construction. Rational bounds enclose its saving strictly between 0.2366639082451 and 0.2366639082452 bits.
- [Repeated-symbol panels](check_reuse.py) test both decoder families in binary64 on an orthonormal symmetric basis for 36 choices of width, model dimension and readout. [Causal averages](check_causal.py) check the coefficient comparison through degree 200, 21,840 rational increments including the equality cases and outward rounding of the 128-position rate interval. The general proofs are in Section 4 and Appendix A.
- [Integer and distortion checks](check_proofs.py) exercise the shift, slice extraction, rectangular lemma and cost formulas. At width 64 and ten copies they verify both size tests for the 8 + 2 split and compare its retained mass with all nine splits before rounding. [The integer grid](check_integral.py) checks the finite part of Theorem C.1 in the standard library. Of 258,023 pairs per form, nine ordinary and eleven centered pairs remain after repetition and composition. Rounded tests cover fifteen, including five binary checks. The other five require primitive systems of maximal minors. The short check verifies the archival arithmetic. The two final commands above reconstruct the matrices and determinants and can take several minutes.
- [Width-three reconstruction](integer_minors.py) recomputes [357 signed minors and six residues](integer_minors.txt) for the centered powers three and five. [The other three cases](integer_blocks.py) reconstruct [185 signed minors and nine residues](integer_blocks.txt) at ordinary widths five and six and centered width four. The latter splits into 32 grades of height 2,048. The common [modular elimination routine](integer_minors.cpp) accepts signed entries. [Independent modular tests](check_modular.py) compare 336 residues with a separate last-pivot calculation. The reader checks row count, prime order, width, integer fields and residue ranges in all three Python modes. [Failure tests](test_certificates.py) require a nonzero exit and no success message for a false transcript of zeros and six malformed outputs. Scripts that rely on assertions for certificate checks stop under optimization. Both reconstruction programs check the prime product against a squared Hadamard bound, reconstruct signed integers by the Chinese remainder theorem and compare the complete archive.
- [The finite enumeration](check_all_widths.py) reduces 48,387 pairs of width and power per polarization to four residual cases and tests smaller binary certificates. [The C verifier](direct_ranks.c) constructs all four full matrices independently. Expect ranks 1,296, 729, 59,049 and 65,536. Peak memory is about 530 MiB. The article specifies the binary generators and the elimination procedure.

The pilot's offline summary uses the archived numeric arrays. Full inference has additional dependencies and downloads. See [the measurement guide](pilot/README.md) for both paths.

## Check the formal correspondence

With Elan, Lean 4.37.0, Mathlib v4.37.0 and the dependencies recorded in [the Lake manifest](lake-manifest.json), run the following from the repository root. The first run may fetch the toolchain, dependencies and Mathlib cache.

```sh
./check-lean.sh
python3 PLDRGeometryExtensions/scripts/replay.py manuscript "$(mktemp -d)"
python3 verify_correspondence.py
python3 -m unittest test_correspondence test_certificates
```

The [correspondence checker](verify_correspondence.py) validates the [proof map](correspondence.json) and [reference numbers](pdf-labels.json), then resolves each theorem and its defining module in Lean. These checks run without a manuscript. Appendix E of the article maps 25 numbered results and 103 table rows to 221 named theorems and specifies the assumptions and exclusions.

### Optional comparison with the article

The offline commands above omit 33 article tests when the PDF is absent. For a full check, install Poppler’s `pdftotext` and run the following commands. CI uses this mode. The [runner](check_article.py) requires the [v1 article](https://arxiv.org/pdf/2612.25854v1) with SHA-256 `28e4a545ab87108540352b293d4ebe9d0ec62de6629794cf8f07e72753e4a48f`. It sets the absolute path before importing the tests and requires all 47 tests to pass without skips.

```sh
export PLDR_MANUSCRIPT_PDF="$PWD/2612.25854v1.pdf"
curl -fsSL --retry 3 https://arxiv.org/pdf/2612.25854v1 -o "$PLDR_MANUSCRIPT_PDF"
python3 -m unittest test_article
python3 check_article.py
```

The PDF comparison reads the numbered headings, the normalized half mixed derivative in (4.1) and the correspondence table in Appendix E. The checker identifies the table by its caption and compares its printed number with both references and the continued headings. Tests that require the article are skipped when the path is unset. Neither check establishes mathematical equivalence.

| Module | Scope |
| --- | --- |
| [OneWire](PLDRGeometry/OneWire.lean) | Symmetric row expansion in the rectangular blow-up, locality, output cut and recovery given spanning |
| [Response](PLDRGeometry/Response.lean) | Gram panel, cross term, mixed derivative along a quadratic path, retraction given a left inverse, visibility from centered rows, covariance given a row identity, rank factorization bound and linearity of the anchor correction |
| [OutputFit](PLDRGeometry/OutputFit.lean) | Distance up to sign for finite arrays, retention for a nonzero response map, energy bound for a contraction, gain thresholds for one head and all heads, exact sign at a square-root scale, loss improvement with a multiplier per call, entry correction score, directional and fixed-map losses, signed and nonnegative scale bounds, prompt normalization, centered-score and pair identities and a bound for two continuous linear maps |
| [CommonRows](PLDRGeometry/CommonRows.lean) | Rank of repeated diagonal blocks, row restriction across contexts, projection losses and index selection |
| [Panel](PLDRGeometry/Panel.lean) | Equality of row means given a shared column and entries drawn from the means, embedding dimension, call inequalities and cyclic kernels for distinct nodes or given injective windows, plus preservation of column inner products by an orthonormal factor |
| [AllWidths](PLDRGeometry/AllWidths.lean) | Scalar steps and rational thresholds given dimension and mass bounds |
| [Integral](PLDRGeometry/Integral.lean) | Integer coordinates, the composition formula, the adjugate identity, rectangular and two-stage estimates, the width-64 split and rounding, two conditional rank bounds and finite cutoffs |
| [Consequences](PLDRGeometry/Consequences.lean) | Conditional ceiling and rate, strict slice comparison, entropy balance, conditional cut and rank implications, uniform edge factorization on active vertices, scalar gaps for constant, component, deterministic and stochastic labels, bridge incidences, two-edge ratio, conditional block bound, conditional causal moment and increment identities, summation of prefix bounds with a necessary condition for equality, support split, diagonal and general symmetric centering identities, paired risk decomposition and distortion bound |
| [TokenWire](PLDRGeometry/TokenWire.lean), [SliceProjectors](PLDRGeometry/SliceProjectors.lean) and [FiniteSelector](PLDRGeometry/FiniteSelector.lean) | Token factors, covering and cuts, plus conditional checks of finite sufficient bounds |
| [Scores](PLDRGeometry/Scores.lean) | Dense rate under the stated wire and approximation laws |

[Audit.lean](Audit.lean) traverses theorem dependencies twice. On Lean 4.37.0 the namespace traversal covers 559 theorem declarations. The module traversal covers 795 across 37 modules, including generated lemmas and private theorems. The corresponding counts on the cited 4.19.0 release were 653 and 688. These totals overlap and vary with compiler-generated declarations. The 221 mapped theorems retain their names and defining modules. Both traversals permit only `propext`, `Classical.choice` and `Quot.sound`. The proofs in the article stand on their own. The generic decoder argument, full all-width dimension proof, prime sieve, general mask bounds, model execution and experimental conclusions fall outside the Appendix E formalization.

The [six additional Lean projects](PLDRGeometryExtensions/README.md) extend the proofs listed in Appendix E. They establish the exact integer recovery threshold at every tensor power with the second input unchanged and show when cyclic measurements determine all visible Gram perturbations.

### Reproducing the rank certificates

The [pilot instructions](pilot/README.md#checking-the-128-token-rank-bounds) separate the offline integer-record audit from full verification of the 4,480 matrix actions. For the specified binary64 panel, the strict count cannot reach 2,079 on any head at $10^{-8}$. At $10^{-9}$ exactly one head reaches that count with equal call weights. The [panel theorems](PLDRGeometryExtensions/ResponseSpectrum/Proofs/Panel.lean) establish general implications over real matrices. The numerical hypotheses are checked separately.

## Citation

If you use the proofs, code or data, please cite the preprint.

Burc Gokden (2026). [*Tensor Restriction and Next-Token Response in Power Law Graph Attention*](https://arxiv.org/abs/2612.25854). arXiv:2612.25854 [cs.LG].

```bibtex
@misc{gokden2026tensorrestrictionnexttokenresponse,
  title         = {Tensor Restriction and Next-Token Response in {Power Law Graph Attention}},
  author        = {Burc Gokden},
  year          = {2026},
  eprint        = {2612.25854},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LG},
  url           = {https://arxiv.org/abs/2612.25854}
}
```
