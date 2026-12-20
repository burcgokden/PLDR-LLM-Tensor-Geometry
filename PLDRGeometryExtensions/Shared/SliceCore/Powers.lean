module

public import SliceCore.Shift

/-! Regroup each index as a word. The Boolean components of the column
word are the shared labels, and the other components are basis indices. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def tensor (X : Matrix I J ℤ) (N : ℕ) : Matrix (Fin N → I) (Fin N → J) ℤ :=
  Matrix.of fun u v => ∏ i, X (u i) (v i)

omit [Fintype I] [Fintype K] in
theorem tensor_mul (X : Matrix I J ℤ) (Y : Matrix J K ℤ) (N : ℕ) :
    tensor (X * Y) N = tensor X N * tensor Y N := by
  ext u v
  simp only [tensor, of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensor_one (I : Type) [DecidableEq I] (N : ℕ) :
    tensor (1 : Matrix I I ℤ) N = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensor]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- A single integer certificate works at every power. -/
theorem repeated (d : ℕ) (c : Bool) :
    ∃ R : Matrix (Bool × Slot d c) (Cell d) ℤ, ∀ N : ℕ,
      tensor (table d c) N * tensor R N = 1 := by
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (two d c)
  exact ⟨R,fun N => by rw [← tensor_mul, hR, tensor_one]⟩

/-- Rank obstruction for any output matrix with these many slice columns. -/
theorem lower (d N : ℕ) (c : Bool) {J : Type} [Fintype J]
    (X : Matrix (Fin N → Cell d) (J × (Fin N → Slot d c)) ℤ)
    (Y : Matrix (J × (Fin N → Slot d c)) (Fin N → Cell d) ℤ) (h : X * Y = 1) :
    ((d+2)^2)^N ≤ Fintype.card J * ((d+2)*(d+3)/2 - (if c then 1 else 0))^N := by
  have e := (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  rw [h, Matrix.rank_one] at e
  simpa only [Cell, Index, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    slots, pow_two] using e

/-- The repetition construction attains the output obstruction exactly
whenever rounding the capacity lower bound up gives 2^N. -/
theorem sharp (d N : ℕ) (c : Bool)
    (h : (2^N - 1) * ((d+2)*(d+3)/2 - (if c then 1 else 0))^N < ((d+2)^2)^N) :
    (∃ R : Matrix (Fin N → Bool × Slot d c) (Fin N → Cell d) ℤ, tensor (table d c) N * R = 1) ∧
    ∀ (J : Type) [Fintype J]
      (X : Matrix (Fin N → Cell d) (J × (Fin N → Slot d c)) ℤ)
      (Y : Matrix (J × (Fin N → Slot d c)) (Fin N → Cell d) ℤ),
      X * Y = 1 → 2^N ≤ Fintype.card J := by
  obtain ⟨R,hr⟩ := repeated d c
  refine ⟨⟨tensor R N, hr N⟩, ?_⟩
  intro J _ X Y he
  by_contra! hj
  exact (not_le.mpr h) ((lower d N c X Y he).trans (Nat.mul_le_mul_right _ (by omega)))

/-- At width 64 this certificate settles one through four copies. -/
theorem width64 (N : ℕ) (hn : N ≤ 4) (c : Bool) :
    (2^N - 1) * (64*65/2 - (if c then 1 else 0))^N < (64^2)^N := by
  interval_cases N <;> cases c <;> decide

end IntegralSlices
