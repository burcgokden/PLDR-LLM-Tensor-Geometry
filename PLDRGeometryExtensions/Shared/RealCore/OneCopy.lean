module

public import RealCore.OneWire

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! One copy of the polarized feature block. The common token wire is suppressed.
The first input selects the identity or a diagonal map. The second input
uses the identity throughout. We prove full span by testing the annihilator. -/

noncomputable section
open Finset Matrix PLDR.Wires
open scoped Kronecker
namespace PLDR.Wires.OneCopy

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Twice the symmetric part of the matrix after multiplying row i by f i. -/
def entry (x : I × I → ℝ) (f : I → ℝ) (i j : I) :=
  f i * x (i,j) + f j * x (j,i)

theorem eval_slice (x : I × I → ℝ) (f : I → ℝ) (P : Mat I) (i j : I) :
    let S := blockSlices (polar P)
    (((diagonal f ⊗ₖ (1 : Mat I)) * S)ᵀ *ᵥ x) (i,j)
      = (∑ b, (entry x f i b) * P j b) / 2 := by
  simp only [mulVec, dotProduct, transpose_apply, Matrix.mul_apply,
    kronecker_apply, diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, mul_one, zero_mul, mul_zero, mem_univ, ite_true, sum_ite_eq]
  simp only [blockSlices, of_apply, polar, mid, wire_apply, swapped, add_div,
    ite_div, zero_div, mul_add, add_mul, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_add_distrib, sum_ite_eq, mem_univ, ite_true, entry]
  simp only [Finset.sum_div, ← Finset.ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem constant_row (x : I × I → ℝ) (f : I → ℝ) (P : Mat I)
    (hp : P = 1 ∨ P = centering I)
    (h : ∀ i j, (∑ b, (entry x f i b) * P j b) / 2 = 0) (i j : I) :
    entry x f i j = entry x f i i := by
  rcases hp with hP | hP <;> subst P <;>
    simp [Matrix.one_apply, centering, mul_ite, mul_sub, Finset.sum_sub_distrib] at h
  · rw [h i j, h i i]
  · linarith only [h i j, h i i]

def factor (d : I → ℝ) (k : Bool) (i : I) := if k then d i else 1
def first (d : I → ℝ) (k : Bool) : Mat I := diagonal (factor d k)

/-- For any injective diagonal, the two concatenated blocks have trivial
left kernel. A right inverse supplies the local output map. -/
theorem two [Nontrivial I] (d : I → ℝ) (hd : Function.Injective d) (P : Mat I)
    (hp : P = 1 ∨ P = centering I) :
    ∃ L : Matrix (I × I) (Bool × (I × I)) ℝ,
      (selectFirst (first d) ⊗ₖ (1 : Mat I)) * attachWire Bool (blockSlices (polar P)) *
        Lᵀ = blockSlices (full I) := by
  apply recover_product
  let T := translatedSlices (blockSlices (polar P)) (first d) 1
  have ker : LinearMap.ker Tᵀ.mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro x hx
    have he (k : Bool) (i j : I) :
        (∑ b, entry x (factor d k) i b * P j b) / 2 = 0 := by
      rw [← eval_slice]
      exact congrFun hx (k,i,j)
    have hu := constant_row x (factor d false) P hp (he false)
    have hv := constant_row x (factor d true) P hp (he true)
    simp [entry, factor] at hu hv
    have hz (i : I) : x (i,i) = 0 := by
      obtain ⟨k,hk⟩ := exists_ne i
      have e : x (i,i) = x (k,k) := by linarith only [hu i k, hu k i]
      have : (d k - d i) * x (i,i) = 0 := by
        linear_combination (hv i k - hv k i) / 2 + d k * e
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hd.ne hk))
    funext ⟨i,j⟩
    by_cases h : i = j
    · subst j
      exact hz i
    · have w : (d i - d j) * x (i,j) = 0 := by
        linear_combination hv i j - d j * hu i j + (2*d i - 2*d j)*hz i
      exact (mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr (hd.ne h))
  change T.rank = _
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ker), Module.finrank_pi]

/-- One selector value cannot suffice even with an arbitrary joint input
map. Symmetry forces duplicate rows before any input map is applied. -/
theorem one_fails [Nontrivial I] (P : Mat I) (F L : Mat (I × I)) :
    F * blockSlices (polar P) * Lᵀ ≠ blockSlices (full I) := by
  intro h
  let S := blockSlices (polar P)
  rw [full_slices, Matrix.mul_assoc] at h
  have right : S * (Lᵀ * F) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.mp h
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  have eq (a : I × I) : S (i,j) a = S (j,i) a := by
    simp only [S, blockSlices, polar, mid, swapped, wire_apply, Matrix.of_apply]
    rw [add_comm]
  have e : (S * (Lᵀ * F)) (i,j) (i,j) = (S * (Lᵀ * F)) (j,i) (i,j) := by
    simp only [Matrix.mul_apply, eq]
  simp [right, hij] at e

/-- Two selector values suffice for either projection. The argument uses
only distinct diagonal entries, so the enumeration may start at zero. -/
theorem two_exist [Nontrivial I] (P : Mat I) (hp : P = 1 ∨ P = centering I) :
    ∃ (A : Bool → Mat I) (L : Matrix (I × I) (Bool × (I × I)) ℝ),
      (selectFirst A ⊗ₖ (1 : Mat I)) * attachWire Bool (blockSlices (polar P)) *
        Lᵀ = blockSlices (full I) := by
  let d (i : I) : ℝ := (Fintype.equivFin I i).val
  have hd : Function.Injective d := by
    intro i j h
    exact (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
  exact ⟨first d, two d hd P hp⟩

end PLDR.Wires.OneCopy
