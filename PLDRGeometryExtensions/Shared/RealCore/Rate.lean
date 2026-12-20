module

public import RealCore.Rank

/-! Optimize over all local maps, including ones which mix features and
tokens. Squeezing the minimum avoids any finite-power saturation assumption. -/
@[expose] public section
noncomputable section
namespace PLDR.Wires
open Matrix Slices Filter Topology
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

def possible (W : Type) [Fintype W] [DecidableEq W] (X : PairMatrix I) (m : ℕ) : Prop :=
  ∃ (A : Matrix (W × I) (W × Fin m × I) ℝ) (B : Mat (W × I))
    (L : Matrix (I × I) (Fin m × (I × I)) ℝ),
    (A ⊗ₖ B) * tokenBlocks (1 : Mat W) (attachWire (Fin m) X) * Lᵀ =
      tokenBlocks (1 : Mat W) (blockSlices (full I))

def minimumLabels (W : Type) [Fintype W] [DecidableEq W] (X : PairMatrix I) : ℕ :=
  sInf {m | possible W X m}

theorem minimum_bounds (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (X : PairMatrix I) (p : ℝ) (B : Mat I) (h : TokenRecovery X p B) :
    Fintype.card I ^ 2 ≤ minimumLabels W X * X.rank ∧
      minimumLabels W X ≤ ⌈(1 + Real.log (Fintype.card (I × I))) / p⌉₊ := by
  obtain ⟨g,size,L,hL⟩ := h
  have ok : possible W X g.length := ⟨_,_,L,hL W⟩
  have hp : possible W X (minimumLabels W X) :=
    Nat.sInf_mem (s := {m | possible W X m}) ⟨g.length,ok⟩
  obtain ⟨A,D,R,hr⟩ := hp
  constructor
  · simpa using raw_cut_with_tokens X (A ⊗ₖ D) R hr
  · rw [← size]
    exact Nat.sInf_le (s := {m | possible W X m}) ok

private theorem overhead (D R : ℝ) (hD : 1 ≤ D) (hr : 0 < R) (hr' : R ≤ D^2)
    (n : ℕ) (hn : 0 < n) :
    (⌈(1 + Real.log (D^n * D^n)) / ((R/D^2)^n)⌉₊ : ℝ) ≤
      (D^2/R)^n * ((2 + 2 * Real.log D) * n) := by
  have hd : 0 < D := by linarith
  have hl := Real.log_nonneg hD
  have hd' : 1 ≤ (D^2/R)^n := one_le_pow₀ ((one_le_div hr).mpr hr')
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    div_eq_mul_inv, ← inv_pow, inv_div]
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have e : 1 + ((n:ℝ) * Real.log D + n * Real.log D) + 1 ≤
      (2 + 2 * Real.log D) * n := by linarith
  have b := mul_le_mul_of_nonneg_right e (show 0 ≤ (D^2/R)^n by positivity)
  linarith

/-- Exact asymptotic binary cost for the unrestricted local problem. -/
theorem optimal_rate (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (h3 : 3 ≤ Fintype.card (Option K)) (c : Bool) :
    let d : ℝ := Fintype.card (Option K)
    let r : ℝ := d*(d+1)/2 - (if c then 1 else 0)
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let m := fun n => minimumLabels (Fin n → S) (power (blockSlices (polar P)) n)
    Tendsto (fun n => Real.logb 2 (m n) / (n:ℝ)) atTop (𝓝 (Real.logb 2 (d^2/r))) := by
  intro d r P m
  have hd : 3 ≤ d := by unfold d; exact_mod_cast h3
  have hr : 0 < r := by unfold r; split <;> nlinarith
  have hr' : r ≤ d^2 := by unfold r; split <;> nlinarith
  have h1 : 1 ≤ d := by linarith
  have hl := Real.log_nonneg h1
  have hd' : 0 < d := by linarith
  apply wire_rate m (K := 2 + 2*Real.log d) (by positivity) (by positivity)
  obtain ⟨B,hB⟩ := polar_token_recovery h3 c
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨lo,hi⟩ := minimum_bounds (Fin n → S) _ _ _ (hB n)
  have cr : (((Fintype.card (Option K)+1).choose 2 - (if c then 1 else 0) : ℕ) : ℝ) = r := by
    have h : (if c then 1 else 0) ≤ (Fintype.card (Option K)+1).choose 2 := by
      have : 0 < (Fintype.card (Option K)+1).choose 2 := Nat.choose_pos (by omega)
      split <;> omega
    rw [Nat.cast_sub h, Nat.cast_choose_two]
    unfold r d
    cases c <;> simp <;> ring
  constructor
  · rw [polar_rank h3 c n, Fintype.card_fun, Fintype.card_fin] at lo
    have le : ((d^n)^2 : ℝ) ≤ (m n : ℝ) * r^n := by
      rw [← cr]
      unfold d m P
      exact_mod_cast lo
    rw [div_pow, pow_right_comm, div_le_iff₀ (by positivity)]
    exact le
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] at hi
    exact (Nat.cast_le.mpr hi).trans (overhead d r h1 hr hr' n hn)

end PLDR.Wires
