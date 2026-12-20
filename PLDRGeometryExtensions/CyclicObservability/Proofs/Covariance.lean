module

public import Proofs.AnchorWitness

/-! Nonsingularity of the limiting active key-value covariance. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def keys {I : Type} [Fintype I] [DecidableEq I] (R : Mat I) (rep : I → Bool) : Mat I :=
  Matrix.of fun i j => if rep j then ((1 : Mat I) i j + R i j)/(1+1) else (1 : Mat I) i j

theorem variance (p : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i < 1) :
    IsUnit (Matrix.diagonal p - vecMulVec p p) := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← coe_mulVecLin,← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  rw [mulVecLin_apply,Matrix.sub_mulVec,sub_eq_zero,Matrix.vecMulVec_mulVec] at hz
  have hv (i : I) : z i = p ⬝ᵥ z := by
    have e := congrFun hz i
    rw [Matrix.mulVec_diagonal] at e
    exact mul_left_cancel₀ (hp i).ne' e
  have e : p ⬝ᵥ z = (∑ i, p i) * (p ⬝ᵥ z) :=
    calc
      _ = ∑ i, p i * z i := rfl
      _ = _ := by rw [Finset.sum_mul]; exact sum_congr rfl fun i _ => congrArg _ (hv i)
  have zero : p ⬝ᵥ z = 0 := by
    apply (mul_eq_zero.mp (show (1-∑ i, p i)*(p ⬝ᵥ z) = 0 by
      rw [sub_mul,one_mul,← e,sub_self])).resolve_left
    linarith
  exact funext fun i => (hv i).trans zero

theorem rotated (R : Mat I) (hR : Rᵀ * R = 1)
    (hn : ∀ x : I → ℝ, R *ᵥ x = -x → x = 0) (rep : I → Bool) :
    IsUnit (keys R rep) := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← coe_mulVecLin,← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  let y : I → ℝ := fun i => if rep i then z i else 0
  have row (i : I) : 2 * z i - y i + (R *ᵥ y) i = 0 := by
    have a : 2 * ((keys R rep) *ᵥ z) i =
        2 * ((1 : Mat I) *ᵥ z) i - ((1 : Mat I) *ᵥ y) i + (R *ᵥ y) i := by
      simp only [mulVec,dotProduct,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      simp only [keys,of_apply,y]
      split <;> ring
    rw [mulVecLin_apply] at hz
    rw [hz,Pi.zero_apply,mul_zero,one_mulVec,one_mulVec] at a
    exact a.symm
  have iso : (R *ᵥ y) ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hR,one_mulVec]
  have ortho : y ⬝ᵥ (y+R *ᵥ y) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi := row i
    change y i * (y i + (R *ᵥ y) i) = 0
    by_cases h : rep i
    · have e : y i = z i := by simp [y,h]
      rw [e] at hi ⊢
      exact mul_eq_zero.mpr (Or.inr (by linarith))
    · rw [show y i = 0 by simp [y,h],zero_mul]
  have zero : y+R *ᵥ y = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [add_dotProduct,ortho,zero_add,dotProduct_add,iso,dotProduct_comm (R *ᵥ y)]
    rw [dotProduct_add,add_comm] at ortho
    exact ortho
  have hy := hn y (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans zero))
  funext i
  have a := row i
  rw [hy,mulVec_zero,Pi.zero_apply] at a
  simp only [Pi.zero_apply]
  linarith

theorem covariance (R : Mat I) (hR : Rᵀ * R = 1)
    (hn : ∀ x : I → ℝ, R *ᵥ x = -x → x = 0) (rep : I → Bool)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i < 1) :
    IsUnit (keys R rep * (Matrix.diagonal p - vecMulVec p p)) :=
  (rotated R hR hn rep).mul (variance p hp hs)

end PLDR.Visible
