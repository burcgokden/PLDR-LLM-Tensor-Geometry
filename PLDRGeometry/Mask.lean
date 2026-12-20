module

public import PLDRGeometry.Wires

@[expose] public section

/-! Masked score tensors in Appendix A. Tokens use zero-based coordinates. -/
noncomputable section
open Finset PLDR.Wires
namespace PLDR

variable {U V I J : Type} [DecidableEq U] [DecidableEq V]

/-- The output coordinate o is an allowed pair. -/
def tokenCoeff (Ω : Finset (U × V)) (u : U) (v : V) (o : ↥Ω) : ℝ :=
  if (u,v) = o.val then 1 else 0

def scoreCoeff (G : Matrix I J ℝ) (Ω : Finset (U × V))
    (q : U × I) (k : V × J) (o : ↥Ω) : ℝ :=
  if (q.1,k.1) = o.val then G q.2 k.2 else 0

theorem score_factor (G : Matrix I J ℝ) (Ω : Finset (U × V)) :
    scoreCoeff G Ω =
      fun q k o => G q.2 k.2 * tokenCoeff Ω q.1 k.1 o := by
  funext q k o
  simp [scoreCoeff, tokenCoeff,mul_ite]

/-- Spectral inputs for token products: projection on a subset of allowed
outputs is local, and a rectangular product consists of two independent wires. -/
structure MaskLaw (U V : Type) (l₁ l₂ : ℝ) where
  H : Finset (U × V) → ℝ
  subset : ∀ {A B : Finset (U × V)}, A.Nonempty → A ⊆ B → H A ≤ H B
  rectangle : ∀ (A : Finset U) (B : Finset V), A.Nonempty → B.Nonempty →
    H (A ×ˢ B) = l₁ * bits A.card + l₂ * bits B.card

variable {l₁ l₂ : ℝ}

omit [DecidableEq U] [DecidableEq V] in
theorem full_mask [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (p : MaskLaw U V l₁ l₂) :
    p.H univ = l₁ * bits (Fintype.card U) + l₂ * bits (Fintype.card V) := by
  simpa using p.rectangle univ univ univ_nonempty univ_nonempty

def causal (s : ℕ) := (univ : Finset (Fin s × Fin s)).filter (fun z => z.2 ≤ z.1)

theorem causal_bounds {s : ℕ} (p : MaskLaw (Fin s) (Fin s) l₁ l₂) (t : Fin s) :
    l₁ * bits (s - t.val : ℕ) + l₂ * bits (t.val + 1 : ℕ) ≤ p.H (causal s) ∧
    p.H (causal s) ≤ (l₁ + l₂) * bits s := by
  have : Nonempty (Fin s) := ⟨t⟩
  have hsub : (Ici t ×ˢ Iic t) ⊆ causal s := by
    intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_Iic.mp hj).trans (mem_Ici.mp hi)⟩
  have hi : (Ici t).Nonempty := ⟨t,mem_Ici.mpr le_rfl⟩
  have hj : (Iic t).Nonempty := ⟨t,mem_Iic.mpr le_rfl⟩
  have hp := hi.product hj
  have lower := p.subset hp hsub
  have upper := p.subset (hp.mono hsub) (subset_univ _)
  rw [p.rectangle _ _ hi hj,Fin.card_Ici, Fin.card_Iic] at lower
  rw [full_mask,Fintype.card_fin,← add_mul] at upper
  exact ⟨lower,upper⟩

end PLDR
