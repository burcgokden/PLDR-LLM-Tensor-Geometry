module

public import Proofs.Translation

/-! All compatible Grams, including the minimum-norm translation. -/
@[expose] public section
noncomputable section
namespace PLDRAffine
open Matrix PLDR Finset

theorem classification {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [Nonempty I]
    (Q : Matrix S I ℝ) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    let X := Q * Wires.centering I
    let B := Qᵀ * Q * Wires.centering I
    let K := Wires.centering I * B
    ∃ G : Matrix I I ℝ, Gᵀ = G ∧ Penrose K G ∧
      ∀ D : Matrix I I ℝ,
        (∃ T : Matrix S I ℝ, normalized ε γ β (PLDR.gram Q) =
          normalized ε γ β (PLDR.gram T) ∧ Tᵀ * T = D) ↔
        ∃ t : ℝ, 0 ≤ t ∧ (X.rank = Fintype.card S → t = 0) ∧
          D = B * G * Bᵀ + Matrix.of (fun _ _ => t) := by
  intro X B K
  have e : K = Xᵀ * X := Kmat Q
  obtain ⟨G,hs,h⟩ := symmetricInverse K (by rw [e,transpose_mul,transpose_transpose])
  refine ⟨G,hs,h,fun D => ?_⟩
  constructor
  · rintro ⟨T,ht,rfl⟩
    have eq : Bmat Q = Bmat T := (sameB Q T he hg β).mp ht
    have hgT : Penrose (Wires.centering I * Bmat T) G := by rw [← eq]; exact h
    let Z := T * Wires.centering I
    let Y := Z * G * Zᵀ * T
    obtain ⟨_,hb,hy,hz⟩ := basePoint T G hs hgT
    change Bmat Y = Bmat T at hb
    change Yᵀ * Y = _ at hy
    change (T-Y)ᵀ * (T-Y) = Tᵀ * T - Yᵀ * Y at hz
    have hY := (sameB Q Y he hg β).mpr (eq.trans hb.symm)
    have hoff := (gram_fiber_one_zero he hg β Y T).1.mp (hY.symm.trans ht)
    obtain ⟨t,hc⟩ := hoff
    have off : Tᵀ * T = Yᵀ * Y + Matrix.of (fun _ _ => t) := by
      ext i j
      simpa only [Matrix.mul_apply,transpose_apply,Matrix.add_apply,of_apply,PLDR.gram] using hc i j
    refine ⟨t,?_,?_,?_⟩
    · rw [off,add_sub_cancel_left] at hz
      obtain ⟨i⟩ := ‹Nonempty I›
      have k := congrArg (fun M => M i i) hz
      change (∑ a, (T-Y) a i * (T-Y) a i) = t at k
      rw [← k]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    · intro hr
      have uniq := (fixed_length Q he hg β).mpr hr
      obtain ⟨i⟩ := ‹Nonempty I›
      have k := hc i i
      rw [← uniq T ht,← uniq Y hY] at k
      linarith
    · rw [off,hy,← eq]
      rfl
  · rintro ⟨t,ht,hr,rfl⟩
    obtain ⟨T,heq,hT⟩ := realize_translation Q G hs h t ht hr
    exact ⟨T,(sameB Q T he hg β).mpr heq.symm,hT⟩

end PLDRAffine
