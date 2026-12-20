module

public import RealCore.Definitions

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! The rows of a slice matrix are input pairs. Each column describes one
output coordinate. The token wire, common to source and target, is suppressed.
For several copies I can be the type of feature words. -/
noncomputable section
namespace PLDR.Wires
open Matrix
open scoped Kronecker

variable {I J O : Type}

/-- Regroup the four indices of the coefficient block used by output_action. -/
def blockSlices (X : Block I I) : Matrix (I × I) (I × I) ℝ :=
  Matrix.of fun ab ij => X ab.1 ij.1 ij.2 ab.2

theorem full_slices [DecidableEq I] :
    blockSlices (full I) = (1 : Matrix (I × I) (I × I) ℝ) := by
  ext ⟨a,b⟩ ⟨i,j⟩
  by_cases ha : i = a <;> simp [blockSlices, full, wire_apply, Matrix.one_apply, ha,
    Ne.symm, eq_comm]

/-- The wire joins the first input to the output, with index J at both ends. -/
def attachWire (J : Type) [DecidableEq J] (X : Matrix (I × I) O ℝ) :
    Matrix ((J × I) × I) (J × O) ℝ :=
  Matrix.of fun row col =>
    if row.1.1 = col.1 then X (row.1.2, row.2) col.2 else 0

def selectFirst (A : J → Mat I) : Matrix I (J × I) ℝ :=
  Matrix.of fun i ja => A ja.1 i ja.2

/-- Concatenate the translated slices, with a common second map B. -/
def translatedSlices [Fintype I] (X : Matrix (I × I) O ℝ)
    (A : J → Mat I) (B : Mat I) : Matrix (I × I) (J × O) ℝ :=
  Matrix.of fun row jo => ((A jo.1 ⊗ₖ B) * X) row jo.2

variable [Fintype I] [Fintype J]

theorem uses_one_wire [DecidableEq J] (X : Matrix (I × I) O ℝ)
    (A : J → Mat I) (B : Mat I) :
    (selectFirst A ⊗ₖ B) * attachWire J X = translatedSlices X A B := by
  ext ⟨a,b⟩ ⟨j,o⟩
  simp [translatedSlices, selectFirst, attachWire, Matrix.mul_apply,
    Fintype.sum_prod_type, mul_ite]

variable [DecidableEq I] [Fintype O]

/-- The right inverse transposes to the map at the output site. X can have
redundant columns, including the original matrix coordinates of a polarization. -/
theorem recover_product [DecidableEq J] (X : Matrix (I × I) O ℝ)
    (A : J → Mat I) (B : Mat I)
    (span : (translatedSlices X A B).rank = Fintype.card (I × I)) :
    ∃ L : Matrix (I × I) (J × O) ℝ,
      (selectFirst A ⊗ₖ B) * attachWire J X * Lᵀ = blockSlices (full I) := by
  have onto : LinearMap.range (translatedSlices X A B).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Matrix.finrank_range_mulVecLin]; exact span)
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective (translatedSlices X A B).mulVec from
      LinearMap.range_eq_top.mp onto)
  exact ⟨Rᵀ, by rw [uses_one_wire, transpose_transpose, hR, full_slices]⟩

/-- O indexes the compressed output support. The converse even allows a joint
input map F, so it also holds for products of separate input maps. -/
theorem cut_bound {U : Type} [Fintype U] (X : Matrix U (J × O) ℝ)
    (F : Matrix (I × I) U ℝ) (L : Matrix (I × I) (J × O) ℝ)
    (recovers : F * X * Lᵀ = blockSlices (full I)) :
    Fintype.card I ^ 2 ≤ Fintype.card J * Fintype.card O := by
  rw [full_slices] at recovers
  have h := (Matrix.rank_mul_le_left (F * X) Lᵀ).trans (Matrix.rank_le_card_width (F * X))
  simpa only [recovers, Matrix.rank_one, Fintype.card_prod, pow_two] using h

open Finset in
-- A row after swapping the two output coordinates of the rectangular map.
theorem eval_row {I J Q : Type} [Fintype I] [Fintype J]
    (A : J → Matrix Q I ℝ) (F : J → Matrix I I ℝ)
    (symm : ∀ j, (F j)ᵀ = F j) (u : Q) (v : I) :
    (∑ j, A j * F j) u v = ∑ x, ∑ j, A j u x * F j v x := by
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
    have h : F j v x = F j x v := congrArg (fun M => M x v) (symm j)
    rw [h]

end PLDR.Wires
