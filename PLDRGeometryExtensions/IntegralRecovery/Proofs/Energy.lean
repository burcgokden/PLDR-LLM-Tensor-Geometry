module
public import Mathlib

/-! Frobenius estimates for the simultaneous-error converse in Theorem C.2. -/
@[expose] public section
noncomputable section
namespace PLGADistortion
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]

def mass (A : Matrix I J ℝ) := ∑ j, ∑ i, (A i j)^2

lemma mass_nonneg (A : Matrix I J ℝ) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma mass_trace (A : Matrix I J ℝ) : mass A = (Aᵀ * A).trace := by
  simp [mass,Matrix.trace,Matrix.mul_apply,pow_two]

lemma mass_rotate [DecidableEq J] (A : Matrix I J ℝ) (U : Matrix J J ℝ)
    (hu : U * Uᵀ = 1) : mass (A * U) = mass A := by
  rw [mass_trace,mass_trace,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,hu,Matrix.one_mul]

variable [DecidableEq I]

lemma diag_basis (A : Matrix I I ℝ) :
    ∃ (U : Matrix I I ℝ) (v : I → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      (A*U)ᵀ * (A*U) = diagonal v ∧
      A.rank = (univ.filter fun i => v i ≠ 0).card := by
  have h : (Aᵀ*A).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self A
  let U : Matrix I I ℝ := h.eigenvectorUnitary
  refine ⟨U,h.eigenvalues,?_,?_,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self _
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at e
    simpa [U,Matrix.mul_assoc,Function.comp_def] using e
  · rw [← rank_transpose_mul_self A,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]

theorem identity_rank (A : Matrix I I ℝ) :
    (Fintype.card I : ℝ) ≤ A.rank + mass (1-A) := by
  classical
  obtain ⟨U,v,hU,hu,he,hr⟩ := diag_basis A
  rw [← mass_rotate _ U hU,Matrix.sub_mul,Matrix.one_mul,hr, mass]
  simp only [← sum_boole, ← card_univ (α := I)]
  have ht (i : I) : (1:ℝ) ≤ (if v i ≠ 0 then (1:ℝ) else 0) +
      ∑ j, ((U - A*U) j i)^2 := by
    by_cases h : v i ≠ 0
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    push Not at h
    have hz := congrArg (fun M => M i i) he
    rw [Matrix.mul_apply,diagonal_apply_eq,h] at hz
    simp only [transpose_apply,← pow_two] at hz
    have hh := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun j => ((A*U) j i)^2) (fun _ _ => sq_nonneg _)).mp hz
    have h0 (j : I) : (A*U) j i = 0 := sq_eq_zero_iff.mp (hh j (mem_univ j))
    have e := congrArg (fun M => M i i) hu
    simp [Matrix.mul_apply,← pow_two] at e
    simp [h, h0, e]
  simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => ht i)

lemma gram_det (A : Matrix I I ℝ) (n : ℕ)
    (hs : mass A ≤ 2 * (Fintype.card I : ℝ) + 2 * n)
    (hn : Fintype.card I ≤ n) : |A.det| ≤ (2:ℝ)^n := by
  have pos : (Aᵀ*A).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self A
  let v := pos.isHermitian.eigenvalues
  have he : A.det ^ 2 = ∏ i, v i := by
    simpa [v,det_mul,pow_two] using pos.isHermitian.det_eq_prod_eigenvalues
  have ht : mass A = ∑ i, v i := by
    rw [mass_trace]; simpa [v] using pos.isHermitian.trace_eq_sum_eigenvalues
  have hprod : ∏ i, v i ≤ ∏ i, 4 * Real.exp (v i/4-1) := by
    refine prod_le_prod₀ (fun i _ => pos.eigenvalues_nonneg i) (fun i _ => ?_)
    linarith [Real.add_one_le_exp (v i/4 - 1)]
  let k := Fintype.card I
  rw [prod_mul_distrib,prod_const,card_univ,← Real.exp_sum] at hprod
  have hsum : ∑ i, (v i/4-1) ≤ ((n-k:ℕ):ℝ) := by
    rw [sum_sub_distrib,← sum_div,← ht,sum_const,card_univ,nsmul_eq_mul,
      Nat.cast_sub hn]
    have : (k : ℝ) ≤ n := by exact_mod_cast hn
    unfold k at *
    linarith
  have hp := (Real.exp_le_exp.mpr hsum).trans (by
    rw [show ((n-k:ℕ):ℝ) = ↑(n-k:ℕ)* (1:ℝ) by simp, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _ : Real.exp ((n-k:ℕ):ℝ) ≤ 4 ^ (n-k))
  have h : A.det^2 ≤ (4:ℝ)^n := by
    rw [he]
    refine hprod.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
    rw [← pow_add, Nat.add_sub_of_le hn]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,← pow_mul,mul_comm n, pow_mul]
  norm_num
  exact h

end PLGADistortion
