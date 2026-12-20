# Shared Lean proofs

The Lake package `PLGAShared` provides three libraries. It imports no Challenge, Solution or project-specific `Proofs` module. The five dependent projects resolve it through the contained path `../Shared`. `GramIdentifiability` uses Mathlib directly.

| Library | Contents | Projects |
| --- | --- | --- |
| [SliceCore](SliceCore/) | Integer slice extraction, threshold estimates and the [all-powers proof](SliceCore/IntegralSolution.lean) | IntegralRecovery, PolarizationPrices, CyclicObservability and RecoveryRates |
| [RealCore](RealCore/) | Matrix convention, signed covering and the [real all-powers theorem](RealCore/Square/AllPowers.lean) | PolarizationPrices and CyclicObservability |
| [SpectralCore](SpectralCore/) | [Leading mass](SpectralCore/Leading.lean), [response spectrum](SpectralCore/Spectrum.lean) and [strict cutoff](SpectralCore/Cutoff.lean) | ResponseSpectrum and RecoveryRates |

Use `lake build` here to compile every shared module. Each nested project's normal build follows only the imports that its proofs need. The [root guide](../README.md#local-checks) lists the checks for a complete project.

## Import map

To use the real and integral all-powers theorems in one Lean file, start in this package.

```lean
module
import RealCore.Square.AllPowers
import SliceCore.IntegralSolution

#check PLDR.Wires.ScalarExtension.all_powers
#check IntegralSlices.integerAllPowers
```

Run the following commands in this directory. The replay writes a log and a matching exit status in a fresh directory. Keep the two files together.

```sh
set -e
lake build
out=$(mktemp -d)
LEAN_NUM_THREADS=1 python3 ../scripts/replay.py shared "$out"
python3 ../scripts/check-shared.py "$out/replay.log"
```

The last command checks both import orders, the two parameter modules in both orders and all 152 modules together, then prints the axioms of the two results.

Keep the Appendix E library in the root Lake environment. The following pairs declare overlapping names in either order. Changing import order cannot resolve them.

| Root module | Extension module | Example of a repeated declaration |
| --- | --- | --- |
| `PLDRGeometry` | `RealCore.Square.AllPowers` | `PLDR.Wires.full` |
| `PLDRGeometry` | `SliceCore.IntegralSolution` | `PLDR.Integral.lift` |
| `PLDRGeometry.Center` | `RealCore.Definitions` | `PLDR.Wires.Block` |

Use a separate Lean process for each development when comparing their statements. The short names `Challenge`, `Solution` and `Proofs` also refer to different modules in different project directories.
