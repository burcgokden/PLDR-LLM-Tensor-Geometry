# Extended Lean proofs for PLGA tensor geometry

**Burc Gokden** · [Manuscript](https://arxiv.org/abs/2612.25854v1) · [Earlier Lean release](https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry/tree/423284acdc9763b8d3bf08ec21499f97377474fa) · [License](../LICENSE) · [Attribution](../NOTICE)

These six Lean projects extend the [manuscript library](../PLDRGeometry/README.md) with results on polarized Gram tensors and next-token response. Each is a separate Lake project with its own theorem statements, proofs, Comparator configuration and source metadata. The project links lead to mathematical guides and a theorem-by-theorem index. Each badge opens the current registration, which identifies the exact commit checked for that project.

| Project directory | Mathematical question | Selected proofs | Registration |
| --- | --- | ---: | :---: |
| [`IntegralRecovery`](IntegralRecovery/) | Exact integer recovery and fixed-grid distortion of polarized Gram tensors | [**40**](IntegralRecovery/comparator.json) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000124.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000124) |
| [`RecoveryRates`](RecoveryRates/) | Bilinear recovery rates and separation of Gram extensions | [**27**](RecoveryRates/comparator.json) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000043.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000043) |
| [`CyclicObservability`](CyclicObservability/) | Minimal cyclic measurements for centered Gram responses | [**52**](CyclicObservability/comparator.json) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000005.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000005) |
| [`PolarizationPrices`](PolarizationPrices/) | Real recovery and Euclidean price bounds for polarized Gram tensors | [**18**](PolarizationPrices/comparator.json) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000062.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000062) |
| [`GramIdentifiability`](GramIdentifiability/) | Identifiability and stability of normalized Gram matrices | [**20**](GramIdentifiability/comparator.json) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000130.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000130) |
| [`ResponseSpectrum`](ResponseSpectrum/) | Response compression and numerical rank under call selection | [**12**](ResponseSpectrum/comparator.json) | [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000171.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000171) |

The six configurations select **169 distinct theorems**. For example, [IntegralRecovery/comparator.json](IntegralRecovery/comparator.json) lists the 40 theorems checked in that project. Its [formalization.yaml](IntegralRecovery/formalization.yaml) maps them to their mathematical sources. Five projects import the [shared package](Shared/). GramIdentifiability only needs its pinned external dependencies. Keep the checkout together with the root license and attribution. Each index marks manuscript results, extensions of their scope and subsequent follow-ups. Additional proofs outside the six lists do not count toward the 169 selections.

See the [import map](Shared/README.md#import-map) before combining results. The real and integral libraries in Shared work together. Their names overlap with the separate Appendix E library.

## Reading the results

1. [Integral recovery](IntegralRecovery/integer.md) establishes the threshold for recovering the ordered product from its polarization and attains it with input two unchanged. The [distortion guide](IntegralRecovery/distortion.md) separates existence of a minimum on every grid, the lower bound for $a>0$ and the zero-loss criterion for $a>0$ and $N\ge1$.
2. [Expansion](RecoveryRates/rates.md) gives a rate for general bilinear maps. [Separation](RecoveryRates/separation.md) explains the limits of extrapolating from diagonal data.
3. [Cyclic observability](CyclicObservability/observability.md) transfers the centered recovery problem to visible decoder responses under explicit hypotheses.
4. [Real recovery](PolarizationPrices/recovery.md) distinguishes the unrestricted minimum from a signed-permutation cover. Fixing input two alone costs no extra labels. [Prices](PolarizationPrices/prices.md) bounds a different optimization problem.
5. [Gram identification](GramIdentifiability/identifiability.md) and [stability](GramIdentifiability/stability.md) study the fiber and its inverse estimates.
6. [Compression](ResponseSpectrum/compression.md) and [call selection](ResponseSpectrum/selection.md) use the output spectrum and the weighted input Gram, respectively. A common mixture can exclude a rank that every individual direction permits in the coupled test.

### Assumptions at a glance

| Proof index | Selected theorem | Scope |
| --- | --- | --- |
| [IntegralRecovery](IntegralRecovery/README.md#proof-index) | [`fixedSecond`](IntegralRecovery/Challenge.lean#L622) | Choose the integer feature maps before the token alphabet. Input two is the identity. The raw polarization uses rational coefficients. The extracted integral splitting works over every commutative ring with identity. |
| [RecoveryRates](RecoveryRates/README.md#proof-index) | [`gamma_tensor`](RecoveryRates/Challenge.lean#L364), [`integer_rate`](RecoveryRates/Challenge.lean#L429) | Expansion multiplies for rectangular spaces. Recovery uses equal positive input dimensions, a common second map and a finite nonempty alphabet. Over the integers minimize over all prime reductions. |
| [CyclicObservability](CyclicObservability/README.md#proof-index) | [`routedCyclic`](CyclicObservability/Challenge.lean#L966), [`routedFrames`](CyclicObservability/Challenge.lean#L950) | The cyclic layout needs at least two padding positions. Under the [routed hypotheses](CyclicObservability/observability.md#layouts-and-implementation), a positive frame size $r$ requires $d+r$ or more enumerated query rows at maximal rank. Decoder edits need distinct, independently perturbable earlier slots excluding the endpoint. For `networkResponse` the first metric output matrix must vanish at the evaluation parameter. |
| [PolarizationPrices](PolarizationPrices/README.md#proof-index) | [`recovery`](PolarizationPrices/Challenge.lean#L171), [`centered_price`](PolarizationPrices/Challenge.lean#L460) | The structured cover restricts the first maps to signed permutations. Entropy fixes the optimal support marginals. Translating the optimum to a price requires explicit local axioms. |
| [GramIdentifiability](GramIdentifiability/README.md#proof-index) | [`compatibleGrams`](GramIdentifiability/Challenge.lean#L113), [`optimal_completion`](GramIdentifiability/Challenge.lean#L247) | Fix the query length and use a positive floor, common shift and gains with at most one missing gain. Sharpness concerns completion with bounded witnesses. Normalized inversion also uses the centered gain and a radial margin. |
| [ResponseSpectrum](ResponseSpectrum/README.md#proof-index) | [`coupled_mixture`](ResponseSpectrum/Challenge.lean#L249), [`spectrum_and_rate`](ResponseSpectrum/Challenge.lean#L113) | Mix energies with common probabilities before sorting. Use the strict cutoff of the weighted stack. Relative energy requires orthonormal Frobenius coordinates, a positive probe count and a nonzero response. |

**Selected theorems** appear in the six configurations. **Additional Lean proofs** have separate statement checks. An **analytic deduction** gives a mathematical argument beyond those checks. A **finite computation** records a result for specified inputs and arithmetic.

### What the indices count

The proof lists distinguish 125 results from the manuscript, nine extensions and 35 follow-ups. Of the 169 selected declarations, 52 are defined in `Solution`, 83 under `Proofs` and 34 in Shared. None of their fully qualified names coincides with the 221 in the Appendix E correspondence. Several propositions express the same mathematics. Adding those counts would double-count results.

Nine additional results lie outside the six lists. They comprise [two grid bounds](IntegralRecovery/Proofs/GridRefinements.lean), the [centered one-label minimum](IntegralRecovery/Proofs/OneLabel.lean), [two interpolation results](RecoveryRates/Proofs/RealPath.lean) and [four panel bounds](ResponseSpectrum/Proofs/Panel.lean). The [distortion guide](IntegralRecovery/distortion.md#the-centered-one-label-minimum) explains why the one-label construction changes both inputs.

### Notation across projects

| Quantity | Convention |
| --- | --- |
| Feature width $w$ | The cyclic arrays use $d=w$. With `Index d` the width is $d+2$. In `allPowers` and `exactResponse` the type `Option K` has size $d+2$. General expansion uses the input dimension. |
| Tokens and rows | In distortion $s=\lvert T\rvert$ after grouping. The manuscript may use a token word space $T_0^N$. The definition `feasible` builds words explicitly. In compression the row count $\nu$ counts probes. |
| Budgets | $N$ counts copies and $m$ labels the first input and output. Use $b_g$ for grid precision, $b_o$ for output size, $b_r$ for the call rank bound and $\mu$ for the radial margin. Individual Lean statements use local names $b$ or $m$. |
| Panels | $k$ counts calls, $M$ denotes model width, $v$ counts vocabulary symbols and $q=w-1$ in the anchor construction. |

[SliceCore](Shared/SliceCore/) supplies integral extraction, the arithmetic construction and joint-image estimates. [RealCore](Shared/RealCore/) supplies the real theorem used by the decoder bridge. [SpectralCore](Shared/SpectralCore/) supports compression, selection and the interpolation norm obstruction. GramIdentifiability is self-contained apart from its pinned external dependencies.

### Using both recovery libraries

In the Shared package, import `RealCore.Square.AllPowers` and `SliceCore.IntegralSolution` in either order. The real square-range helpers live under `IntegralSlices.RealBounds`, including `square_minor`. Use `IntegralSlices.Bounds` for the integral estimates. The public conclusions remain `PLDR.Wires.ScalarExtension.all_powers` and `IntegralSlices.integerAllPowers`. The [joint import check](scripts/check-shared.py) compares the tracked modules with the completed replay and loads them in one Lean environment.

## Local checks

Use Git, the pinned Lean and Mathlib 4.37.0 toolchain, Python 3.12 with a virtual environment, Ruby and Linux with Bubblewrap. From the repository root, choose one project. Run each project in its own directory under `PLDRGeometryExtensions/`.

```sh
set -e
cd PLDRGeometryExtensions
python3 -m pip install -r scripts/requirements.txt
python3 scripts/check-lean-sources.py
out=$(mktemp -d)
(cd Shared && lake exe cache get && lake build && LEAN_NUM_THREADS=1 python3 ../scripts/replay.py shared "$out/Shared")
(cd Shared && python3 ../scripts/check-shared.py "$out/Shared/replay.log")
cd IntegralRecovery
python3 ../scripts/metadata.py
ruby ../scripts/validate-formalization.rb
lake exe cache get
lake build
for flags in "" -O -OO; do
  python3 $flags ../scripts/test-checks.py
  python3 $flags ../scripts/examples.py
done
python3 ../scripts/check-axioms.py > "$out/owners.log"
LEAN_NUM_THREADS=1 python3 ../scripts/replay.py project "$out" --shared-log "$out/Shared/replay.log"
python3 ../scripts/render.py
python3 ../scripts/staged_comparator.py "$out/comparator"
```

The source scan includes the manuscript sources, all six projects and the shared package. Each `Challenge.lean` imports only Mathlib and deliberately leaves exactly one `sorry` for each selected proposition. The corresponding `Solution.lean` exports the proofs. The compiled audit checks the defining module, theorem membership and transitive axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

Replay compares the full verbose module list with tracked sources, qualifies local names by project and checks each compiled owner against a local or shared replay. Run each checker with one Lean worker. Builds can use more. The script saves the unmodified module stream in `replay.log` and the exit code in `replay.status`. The separate `replay.json` records elapsed seconds, the thread setting and peak child RSS in bytes on Linux. CI prints the values in the job log and summary. They measure the replay command alone. The project command runs `lake env leanchecker -v Proofs Solution`. Run `lake env leanchecker -v RealCore SliceCore SpectralCore` once via the Shared step above. The manuscript uses `lake env leanchecker -v PLDRGeometry`. In this selection 52 targets belong to Solution, 83 to Proofs and 34 to Shared. The module inventories include auxiliaries and cover 132 local, 152 shared and 38 manuscript modules (322 total). Run `python3 scripts/inventory.py` from this directory to compare the text with tracked sources. Add `--logs DIR` for a directory containing `manuscript`, `Shared` and the six project subdirectories, each with `replay.log` and `replay.status`. Each replay also runs a separate axiom audit over all theorems defined in the imported modules, including private and generated lemmas. The counts depend on the sources and toolchain.

Some combined statements retain explicit local proofs of standard type class instances. A single file would otherwise reuse one automatically generated proof across two former modules. The names keep the exported definitions stable on the pinned toolchain. The small local linter exceptions concern those names alone. Recheck all exported definitions on any toolchain change.

The example runner checks the file list for its project before running the examples. The twelve examples exercise finite cases. The renderer uses [Verso v4.37.0](https://github.com/leanprover/verso/tree/v4.37.0) to build a preview of `Challenge.lean`. The final Comparator command requires a working namespace sandbox. The [CI workflow](../.github/workflows/proofs.yml) runs a manuscript job, a shared build and replay job, and one job per project.

## Sources and AI assistance

Burc Gokden is the author and responsible maintainer. OpenAI Codex assisted with the mathematical arguments, formalization, examples and documentation. Each project's `formalization.yaml` maps the selected theorems to the manuscript or to extensions explained in the project guides. The theorem index links each statement to its Lean proof.

### What the workflow compares

Run the last command from a clean checkout with a real `.lake/packages` directory on the same filesystem. The [staging script](scripts/staged_comparator.py) exports the selected project from the checked-out Git tree. Five projects use the sibling path `../Shared`. Within the disposable copy the script places those exact tracked sources under `Shared` and changes only that path in the two Lake files. Shared writes under the project's writable build cache. GramIdentifiability requires no path change. The original manifests stay in place.

The script moves the local dependency cache for the duration of the run and restores it on exit. It calls [verify-comparator.sh](scripts/verify-comparator.sh) with sandboxing enabled. The report must cover dependency resolution, both builds and exports, statement equality, axiom checking, Lean, NanoDa and con-ron. Run the wrapper directly where sibling dependencies are visible. A staged result describes the staged layout.

The workflow runs on pushes to `main`, pull requests and manual dispatch. Each of eight jobs records its checked-out revision, capacity, logs and outcome. Inspect the recorded SHA for pull-request builds. The manuscript job runs the offline numerical checks and the pinned article tests. Shared replays once and supplies its module inventory to every project. The six independent jobs check their own metadata, examples, ownership, replay, rendering and comparison. Artifacts are retained for 14 days.
