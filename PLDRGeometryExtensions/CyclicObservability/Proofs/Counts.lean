module

public import Proofs.Narrow

/-! Per-call dimensions, embedding and vocabulary minima and the
nullspace obstruction for the intervention windows. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires

theorem per_call {I F : Type} [Fintype I] [Nonempty I] [AddCommGroup F] [Module ℝ F]
    (k b : ℕ) (A : space I →ₗ[ℝ] (Fin k → Fin b → ℝ))
    (D : (Fin k → Fin b → ℝ) →ₗ[ℝ] F) (h : Function.Injective (D.comp A)) :
    (Fintype.card I + 1).choose 2 - 1 ≤ k*b := by
  have hi : Function.Injective A := fun _ _ e => h (congrArg D e)
  have a := LinearMap.finrank_le_finrank_of_injective hi
  simpa [dimension,Module.finrank_pi_fintype] using a

theorem call_count (d k : ℕ) (hd : 3 ≤ d) :
    (d+1).choose 2 - 1 ≤ k*d ↔ d/2+1 ≤ k := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (d+1) d]
  let t := d/2
  by_cases e : d = 2*t
  · rw [show d/2 = t by rfl, e]
    exact Panel.call_bound _ _ (by omega)
  · have e' : d = 2*t+1 := by omega
    rw [show d/2 = t by rfl,e']
    exact OddPanel.call_bound _ _ (by omega)

theorem least_dimension (d b : ℕ) (hd : 3 ≤ d) :
    (d+1).choose 2 - 1 ≤ (d/2+1)*b ↔ d-1+d%2 ≤ b := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (d+1) d]
  let t := d/2
  by_cases e : d = 2*t
  · have r : d*(d+1)/2 = t*(d+1) := by rw [e,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    rw [r,show d%2 = 0 by omega,add_zero]
    constructor
    · intro h
      by_contra! hb
      have a := Nat.mul_le_mul_left (t+1) (show b+2 ≤ d by omega)
      change t*(d+1)-1 ≤ (t+1)*b at h
      nlinarith [Nat.sub_add_cancel (show 1 ≤ t*(d+1) by nlinarith)]
    · intro h
      have a := Nat.mul_le_mul_left (t+1) (show d ≤ b+1 by omega)
      change t*(d+1)-1 ≤ (t+1)*b
      nlinarith [Nat.sub_add_cancel (show 1 ≤ t*(d+1) by nlinarith)]
  · have e' : d = 2*t+1 := by omega
    have r : d*(d+1)/2 = d*(t+1) := by
      rw [show d+1 = (t+1)*2 by omega,← mul_assoc,Nat.mul_div_cancel _ (by decide)]
    rw [r,show d-1+d%2 = d by omega]
    constructor
    · intro h
      by_contra! hb
      have a := Nat.mul_le_mul_left (t+1) hb
      change d*(t+1)-1 ≤ (t+1)*b at h
      nlinarith [Nat.sub_add_cancel (show 1 ≤ d*(t+1) by nlinarith)]
    · intro h
      exact (Nat.sub_le _ _).trans (by rw [mul_comm d]; exact Nat.mul_le_mul_left _ h)

theorem model_minimum (d D v : ℕ) (hd : 3 ≤ d) (hm : d ∣ D) :
    (d+1).choose 2 - 1 ≤ (d/2+1)*min d (min (D-1) (v-1)) ↔
      (if d%2 = 0 then d else 2*d) ≤ D ∧ d+d%2 ≤ v := by
  rw [least_dimension d _ hd]
  split
  · omega
  · obtain ⟨k,rfl⟩ := hm
    by_cases hk : k ≤ 1
    · have := Nat.mul_le_mul_left d hk
      omega
    · have := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
      omega

theorem window_size (a d ν : ℕ) (hν : 1 ≤ ν) (Q : Matrix (Fin a) (Fin d) ℝ)
    (hQ : Q.rank = min a d)
    (U : Matrix (Fin a) (Fin ν) ℝ) (h : Uᵀ * U = 1) (ho : Qᵀ * U = 0) :
    d+ν ≤ a := by
  have hu : ν ≤ U.rank := by
    have e := Matrix.rank_mul_le_right Uᵀ U
    rwa [h,Matrix.rank_one,Fintype.card_fin] at e
  have hi : LinearMap.range U.mulVecLin ≤ LinearMap.ker Qᵀ.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,ho,zero_mulVec]
  have hk := Submodule.finrank_mono hi
  have hn := Qᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hk
  rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose,hQ,Module.finrank_pi,
    Fintype.card_fin] at hn
  omega

end PLDR.Visible
