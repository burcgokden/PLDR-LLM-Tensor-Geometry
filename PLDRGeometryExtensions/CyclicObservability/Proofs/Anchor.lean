module

public import Proofs.Visibility

/-! The anchor argument uses no special ordering of the non-anchor
features. Only the orientation coverage of the selected entries matters. -/
@[expose] public section
noncomputable section
namespace PLDR.Panel
open Matrix PLDR.Wires Finset

theorem anchor_kernel {I : Type} [Fintype I] [DecidableEq I] (o : I)
    (L : Mat I) (hs : Lᵀ = L) (ht : ∑ i, ∑ j, L i j = 0)
    (ha : ∀ j, j ≠ o → (L * (1 - average I)) o j = 0)
    (hp : ∀ i j, i ≠ o → j ≠ o →
      (L * (1 - average I)) i j = 0 ∨ (L * (1 - average I)) j i = 0) :
    L = 0 := by
  let u (i : I) := (∑ j, L i j) / Fintype.card I
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    let : Nonempty I := ⟨o⟩
    positivity
  have row (i : I) : ∑ j, L i j = Fintype.card I * u i := by
    unfold u
    rw [mul_div_cancel₀ _ hn]
  have entry (i j : I) (h : (L * (1 - average I)) i j = 0) : L i j = u i := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, sub_eq_zero,
      Matrix.mul_apply] at h
    simpa [average, div_eq_mul_inv, ← Finset.sum_mul, u] using h
  have symm (i j : I) : L i j = L j i := congrArg (fun M => M j i) hs
  have a (j : I) : L o j = u o := by
    by_cases e : j = o
    · subst j
      have z : ∑ k, (L o k - u o) = 0 := by
        simp only [sum_sub_distrib, row, sum_const, card_univ, nsmul_eq_mul, sub_self]
      rw [sum_eq_single o (fun k _ hk => sub_eq_zero.mpr (entry o k (ha k hk))) (by simp)] at z
      exact sub_eq_zero.mp z
    · exact entry o j (ha j e)
  have b (j : I) : L j o = u o := (symm j o).trans (a j)
  have repr (i j : I) : ∃ k, L i j = u k := by
    by_cases e : i = o
    · subst i; exact ⟨o,a j⟩
    by_cases f : j = o
    · subst j; exact ⟨o,b i⟩
    rcases hp i j e f with h|h
    · exact ⟨i,entry i j h⟩
    · exact ⟨j,(symm i j).trans (entry j i h)⟩
  have eq := anchored_means u L o row b repr
  have same (i j : I) : L i j = u o := by
    obtain ⟨k,hk⟩ := repr i j
    exact hk.trans (eq k)
  simp only [same, sum_const, card_univ, nsmul_eq_mul, mul_eq_zero, hn, false_or] at ht
  ext i j
  exact (same i j).trans ht

/-- A repeated-symbol panel with at most d-1 real measurements per call
obeys a different dimension bound from the full-width panel. -/
theorem anchor_minimal (d k : ℕ) (hd : 3 ≤ d) :
    (d+1).choose 2 - 1 ≤ k*(d-1) ↔ (d+3)/2 ≤ k := by
  have e := Nat.two_mul_choose_two (d+1)
  rw [Nat.add_sub_cancel] at e
  have h : 0 < d-1 := by omega
  have f : 2*((d+1).choose 2 - 1) = (d+2)*(d-1) := by
    have h₁ : 0 < (d+1).choose 2 := Nat.choose_pos (by omega)
    rw [Nat.mul_sub, e]
    have hh : (d+1)*d = (d+2)*(d-1) + 2 := by
      have hd' : d-1+1 = d := by omega
      nlinarith
    omega
  rw [← Nat.mul_le_mul_left_iff (show 0 < 2 by decide), f, ← Nat.mul_assoc,
    Nat.mul_le_mul_right_iff h]
  omega

end PLDR.Panel
