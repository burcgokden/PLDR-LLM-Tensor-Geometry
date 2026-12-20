module

public import Mathlib

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

namespace PLDR.Wires
abbrev Mat (I : Type) := Matrix I I ℝ
end PLDR.Wires
