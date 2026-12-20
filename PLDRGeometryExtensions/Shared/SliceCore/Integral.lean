module

public import Mathlib

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! Integer tests for zero-sum symmetric arrays. -/
namespace PLDR.Integral
open Finset Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def row (F : I → I → ℤ) (i : I) : ℤ := ∑ j, F i j

def lift (o : I) (F : I → I → ℤ) (i j : I) : ℤ :=
  F i j - (if j = o then row F i else 0) + (if i = o then row F j else 0)

theorem row_lift_zero (o : I) (F : I → I → ℤ)
    (h : ∑ i, row F i = 0) (i : I) : row (lift o F) i = 0 := by
  unfold row at h
  unfold row lift
  by_cases hi : i = o
  · simp [hi, sum_add_distrib, sum_sub_distrib, row, h]
  · simp [hi, sum_sub_distrib, row]

theorem lift_symmetrizes (o : I) (F : I → I → ℤ)
    (hs : ∀ i j, F i j = F j i) (i j : I) :
    lift o F i j + lift o F j i = 2 * F i j := by
  unfold lift
  rw [hs j i]
  ring

theorem integer_lift_slice (o : I) (F : I → I → ℤ)
    (hs : ∀ i j, F i j = F j i) (h : ∑ i, row F i = 0) (i j : I) :
    (((lift o F i j : ℚ) - (row (lift o F) i : ℚ) / Fintype.card I) +
      ((lift o F j i : ℚ) - (row (lift o F) j : ℚ) / Fintype.card I)) / 2 = F i j := by
  rw [row_lift_zero o F h, row_lift_zero o F h]
  have he : (lift o F i j : ℚ) + lift o F j i = 2 * (F i j : ℚ) := by
    exact_mod_cast lift_symmetrizes o F hs i j
  simp only [Int.cast_zero, zero_div, sub_zero, he]
  ring

end PLDR.Integral
