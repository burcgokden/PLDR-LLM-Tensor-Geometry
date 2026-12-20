module

public import SliceCore.Integral
public import SliceCore.Powers

/-! Integral change of coordinates for the centered polarization. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix Finset PLDR.Integral

variable {I : Type} [Fintype I] [DecidableEq I]

def shear (o : I) : Matrix I I ℤ :=
  Matrix.of fun i j => if i = o ∧ j ≠ o then 1 else 0

theorem shear_sq (o : I) : shear o * shear o = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = o <;> simp [shear,h]

theorem colsum (o j : I) :
    ∑ i, ((1 : Matrix I I ℤ) - shear o) i j = if j = o then 1 else 0 := by
  by_cases h : j = o <;> simp [Matrix.one_apply, shear, h, sum_sub_distrib]

theorem total (o : I) (F : Matrix I I ℤ) (h : F o o = 0) :
    let U := (1 : Matrix I I ℤ) - shear o
    ∑ i, PLDR.Integral.row (U * F * Uᵀ) i = 0 := by
  intro U
  have right (i : I) : PLDR.Integral.row (U * F * Uᵀ) i = (U * F) i o := by
    simp only [PLDR.Integral.row, Matrix.mul_apply, transpose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, U, colsum]
    simp [mul_ite]
  simp only [right, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, U, colsum]
  simp [ite_mul, h]

/-- The same two inverse integer matrices work for every symmetric input
with a zero corner. The displayed test is the symmetric part after
subtracting row means in the rational polarization. -/
theorem extract (o : I) :
    ∃ U W : Matrix I I ℤ, W * U = 1 ∧ U * W = 1 ∧
      ∀ F : Matrix I I ℤ, Fᵀ = F → F o o = 0 →
        ∃ M : Matrix I I ℤ, (∀ i, PLDR.Integral.row M i = 0) ∧
          ∀ i j, (((M i j : ℚ) - (PLDR.Integral.row M i : ℚ) / Fintype.card I) +
            ((M j i : ℚ) - (PLDR.Integral.row M j : ℚ) / Fintype.card I)) / 2 = (U * F * Uᵀ) i j := by
  let U := (1 : Matrix I I ℤ) - shear o
  refine ⟨U, 1 + shear o, ?_, ?_, ?_⟩
  · simp [U, Matrix.add_mul, Matrix.mul_sub, shear_sq]
  · simp [U, Matrix.mul_add, Matrix.sub_mul, shear_sq]
  intro F hs hz
  let B := U * F * Uᵀ
  have hB : Bᵀ = B := by
    simp only [B, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  have h : ∀ i j, B i j = B j i := fun i j => congrArg (fun T => T j i) hB
  exact ⟨Matrix.of (PLDR.Integral.lift o B), row_lift_zero o B (total o F hz),
    integer_lift_slice o B h (total o F hz)⟩

/-- Base change does not require division in the target ring. -/
theorem universal (d : ℕ) (c : Bool) :
    ∃ R : Matrix (Bool × Slot d c) (Cell d) ℤ, ∀ (N : ℕ) (A : Type) [CommRing A],
      (tensor (table d c) N).map (Int.castRingHom A) *
        (tensor R N).map (Int.castRingHom A) = 1 := by
  obtain ⟨R,h⟩ := repeated d c
  refine ⟨R, fun N A _ => ?_⟩
  ext i j
  have hh := congrArg (fun M => (Int.castRingHom A) (M i j)) (h N)
  simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, apply_ite] using hh

end IntegralSlices
