# Manuscript proofs for PLGA tensor geometry

[arXiv:2612.25854](https://arxiv.org/abs/2612.25854) · [Appendix E](https://arxiv.org/pdf/2612.25854v1#page=111) · [Proof map](../correspondence.json) · [Lean imports](../PLDRGeometry.lean) · [Local checks](#local-checks)

`PLDRGeometry` is the Lean library for the manuscript *Tensor Restriction and Next-Token Response in Power Law Graph Attention*. Appendix E maps 25 numbered results and related calculations to 221 named theorems in 103 table rows. Each row of the [proof map](../correspondence.json) lists the paper reference, defining modules, theorem names and scope. Read the `scope` field to see which hypotheses Lean assumes and which parts of the argument remain in the paper.

## Reading order

**Start with two queries.** In [Example 3.2](Examples.lean#L18), the rows $(0,1)$ and $(1,2)$ give the same squared distance between features. With unit gains, zero shift and a positive floor, their normalized Grams differ. Pairwise distances alone lose the position of the origin.

**Find the missing information.** [Theorem 3.1](Gram.lean#L213) adds the centered diagonal to the distances. For common gains and shifts, at most one zero gain and a common positive floor, equality of these data is equivalent to equality of the normalized Grams. The two Grams can differ only by a constant shared by every entry. [Two zero gains](Examples.lean#L39) can hide a change in squared distance from zero to four.

**Fix the query length.** [Corollary 3.3](FixedLength.lean#L71) gives the exact uniqueness test. Center the features within each row of the query matrix. The observation determines the Gram at that length exactly when the centered query matrix has full row rank. The query factor itself can still change by a left isometry.

## Proof index

These links open selected declarations. The [complete map](../correspondence.json) uses the labels in [`pdf-labels.json`](../pdf-labels.json).

| Paper | Starting points in Lean | What to check |
| --- | --- | --- |
| §§2–3 | [Anchored distances](Gram.lean#L39) · [Normalized observations](Gram.lean#L213) · [Fixed length](FixedLength.lean#L71) | How the diagonal and squared distances determine inner products, and when centering leaves an ambiguity. |
| Theorem 4.1 | [Gram perturbation](Response.lean#L15) · [Mixed derivative](Response.lean#L37) · [Retraction](Response.lean#L75) | The quadratic path isolates a cross term. The derivative lemma assumes local differentiability and continuity of the differential at the base point. |
| Theorems 4.2–4.3 | [Row visibility](Response.lean#L91) · [Even](Panel.lean#L15) and [odd](Panel.lean#L210) call bounds · [Shared column](Panel.lean#L176) | The panel proofs cover cyclic moments and the equality of row means under the stated column hypotheses. The paper supplies the analytic decoder construction. |
| Theorem 4.4 | [Response covariance](Response.lean#L99) | The covariance identity assumes a scaled row identity. The spectral optimization is a separate step. |
| §5 | [Pair energy](Rows.lean#L65) · [Transfer](Transfer.lean#L98) · [One row across contexts](CommonRows.lean#L122) | A single row index can attain at most twice the total squared error of the context means. |
| §6 | [Gram price](Wires.lean#L72) · [Centered price](Bridge.lean#L56) · [Feature recovery](SliceProjectors.lean#L500) · [Token recovery](TokenWire.lean#L66) | At width at least three, both polarizations admit recovery at every power with a common action on input two. |
| §7 | [Rank change](Rank.lean#L72) · [Cache identity](Examples.lean#L106) | The rank example and the weighted identity are algebraic. The paper gives the softmax arguments. |
| §§9–10 and Appendix D | [Pooled loss](OutputFit.lean#L71) · [Ridge identity](Examples.lean#L181) | These identities concern supplied real arrays. The [checkpoint study](../pilot/README.md) describes the measurements. |
| Appendix A | [Causal rectangles](Mask.lean#L46) · [Uniform components](Consequences.lean#L60) · [Dense scores](Scores.lean#L47) | Check the mask law, the support condition for factorization and the assumptions on the score matrix. |
| Appendix B | [Square threshold](AllWidths.lean#L17) · [Rectangular bound](AllWidths.lean#L23) | The scalar bounds are steps in the spanning argument. |
| Appendix C | [Integer lift](Integral.lean#L33) · [Rounding loss](Integral.lean#L57) | The lift starts with a symmetric integer array of total sum zero. The loss bound tracks two rounding stages. See [IntegralRecovery](../PLDRGeometryExtensions/IntegralRecovery/README.md) for the extended construction. |

## Local checks

Run these commands from the repository root with [Elan](https://github.com/leanprover/elan) and Python 3. The root [toolchain](../lean-toolchain) and [Lake manifest](../lake-manifest.json) pin Lean and Mathlib 4.37.0.

```sh
./check-lean.sh
python3 verify_correspondence.py
LEAN_NUM_THREADS=1 python3 PLDRGeometryExtensions/scripts/replay.py manuscript "$(mktemp -d)"
```

The [build script](../check-lean.sh) builds the library and runs [`Audit.lean`](../Audit.lean) to print axiom dependencies. The [correspondence checker](../verify_correspondence.py) resolves each named theorem in its defining module. The replay covers the 37 modules in this directory plus the top-level [`PLDRGeometry.lean`](../PLDRGeometry.lean). The [article checks](../README.md#optional-comparison-with-the-article) also compare the proof map with the pinned PDF.

After the build, inspect the assumptions of Theorem 3.1 and Corollary 3.3 directly in Lean.

```sh
lake env lean --stdin <<'LEAN'
import PLDRGeometry
#check PLDR.gram_fiber_one_zero
#check PLDR.fixed_length
LEAN
```

## Related projects

The [six registered extensions](../PLDRGeometryExtensions/README.md) have their own Lake projects, theorem selections and registration badges. Their 169 selected statements overlap mathematically with this library. Keep the counts separate and use the [import map](../PLDRGeometryExtensions/Shared/README.md#import-map) before combining libraries.

[Repository overview](../README.md) · [License](../LICENSE) · [Attribution](../NOTICE)
