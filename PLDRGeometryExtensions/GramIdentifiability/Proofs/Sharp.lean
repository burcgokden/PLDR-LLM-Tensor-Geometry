module

public import Proofs.Uniqueness

@[expose] public section
noncomputable section
namespace PLDR
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Testing pairs at length one detects exactly the allowed gain patterns. -/
theorem gain_threshold {ε : ℝ} (he : 0 < ε) (γ β : I → ℝ) :
    AtMostOneZero γ ↔ ∀ Q R : Unit → I → ℝ,
      normalized ε γ β (gram Q) = normalized ε γ β (gram R) →
        delta (gram Q) = delta (gram R) := by
  constructor
  · intro hg Q R h
    obtain ⟨h₁,h₂⟩ := gram_fiber_one_zero he hg β Q R
    exact (h₂.mp (h₁.mp h)).1
  · intro agree i j hi hj
    by_contra hij
    obtain ⟨Q,R,h,e,f⟩ := two_zero_gains i j hij ε γ β hi hj
    rw [agree Q R h, f] at e
    norm_num at e

/-- Even when one gain vanishes, every long enough query has another Gram
with the same observation. The constant vector is lost by centering. -/
theorem long_collision {S : Type} [Fintype S] (Q : Matrix S I ℝ)
    (hlen : Fintype.card I ≤ Fintype.card S) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    ∃ T : Matrix S I ℝ, normalized ε γ β (gram Q) = normalized ε γ β (gram T) ∧
      gram Q ≠ gram T := by
  classical
  by_contra! uniq
  have hr := (fixed_length Q he hg β).mp uniq
  let A := Q * Wires.centering I
  have h₁ : A.mulVecLin (fun _ => 1) = 0 := by
    rw [mulVecLin_apply]
    dsimp only [A]
    rw [← mulVec_mulVec]
    have hz : Wires.centering I *ᵥ (fun _ => 1) = 0 := by
      ext i
      have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
      simp [mulVec, dotProduct, Wires.centering, Finset.sum_sub_distrib, hc]
    rw [hz, mulVec_zero]
  have hk := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at hk
  change A.rank = _ at hr
  have hb : LinearMap.ker A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have h := (LinearMap.ker_eq_bot.mp hb) (h₁.trans (map_zero _).symm)
  have : (1:ℝ) = 0 := congrFun h (Classical.arbitrary I)
  norm_num at this

end PLDR
