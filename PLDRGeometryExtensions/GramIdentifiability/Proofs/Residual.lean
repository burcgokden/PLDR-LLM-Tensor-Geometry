module

public import Proofs.Sharp

/-! Complete statement of the residual-input theorem. The function pre can
be the increment of the final residual unit, with an arbitrary incoming map. -/
@[expose] public section
noncomputable section
open PLDR
namespace PLDRAffine

theorem residual {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
    [DecidableEq I] [Nontrivial I] {ε : ℝ} (he : 0 < ε) (γ β : I → ℝ)
    (Q : S → I → ℝ) (R : T → I → ℝ) :
    (AtMostOneZero γ →
      let U := normalized ε γ β (gram Q)
      let V := normalized ε γ β (gram R)
      (U = V ↔ Offset (gram Q) (gram R)) ∧
      (Offset (gram Q) (gram R) ↔ delta (gram Q) = delta (gram R) ∧
        center (PLDR.diag (gram Q)) = center (PLDR.diag (gram R))) ∧
      (∀ φ : (I → ℝ) → I → ℝ, U = V → φ ∘ U = φ ∘ V) ∧
      (∃ X Y : Unit → I → ℝ,
        normalized ε γ β (gram X) ≠ normalized ε γ β (gram Y) ∧
        ∀ (prior pre : (I → ℝ) → I → ℝ) (η : ℝ) (_ : 0 < η) (b : I → ℝ),
          let φ := fun z => normalize η 0 b (prior z + pre (prior z))
          φ ∘ normalized ε γ β (gram X) = φ ∘ normalized ε γ β (gram Y))) ∧
    (¬ AtMostOneZero γ → ∃ X Y : Unit → I → ℝ,
      normalized ε γ β (gram X) = normalized ε γ β (gram Y) ∧
      ¬ Offset (gram X) (gram Y)) := by
  constructor
  · intro hg
    obtain ⟨h₁,h₂⟩ := gram_fiber_one_zero he hg β Q R
    refine ⟨h₁,h₂,fun φ h => shared_map φ h,?_⟩
    obtain ⟨i,j,hij⟩ := exists_pair_ne I
    let X : Unit → I → ℝ := fun _ _ => 0
    let Y : Unit → I → ℝ := fun _ x => if x = i then 1 else 0
    refine ⟨X,Y,?_,?_⟩
    · intro eq
      obtain ⟨c,hc⟩ := (gram_fiber_one_zero he hg β X Y).1.mp eq
      have h := hc i i
      have k := hc j j
      simp [X,Y,gram,hij.symm] at h k
      linarith
    · intro prior pre η _ b
      funext a x
      simp [PLDR.normalize]
  · intro bad
    unfold AtMostOneZero at bad
    push Not at bad
    obtain ⟨i,j,hi,hj,hij⟩ := bad
    obtain ⟨X,Y,eq,hx,hy⟩ := two_zero_gains i j hij ε γ β hi hj
    refine ⟨X,Y,eq,fun h => ?_⟩
    rw [((offset_geometry _ _).mp h).1,hy] at hx
    norm_num at hx

end PLDRAffine
