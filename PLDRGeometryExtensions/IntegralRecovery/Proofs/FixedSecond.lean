module
public import SliceCore.IntegralSolution

/- Move the square second factor to the output using its two-sided inverse.
The second input then acts by the identity on the rational coefficients. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma commuteExtraction (A W : Matrix I I ℚ) :
    kronecker (1 : Matrix I I ℚ) W * kronecker (A*W) (1 : Matrix I I ℚ) =
      kronecker A (1 : Matrix I I ℚ) * kronecker W W := by
  simp only [kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The sharp threshold permits the identity at input two, with integral feature
maps chosen uniformly over token types. The power can be zero. -/
theorem fixedSecond (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) :
    let I := Fin N → Index d
    ceiling d c N ≤ m ↔
      ∃ (A : Fin m → Matrix I I ℤ)
        (L : Fin m → Matrix (Fin N → Cell d) (I × I) ℤ),
      ∀ (T : Type) [Fintype T] [DecidableEq T],
        (∑ j, kronecker (asRat (kronecker (1 : Matrix T T ℤ) (A j)))
          (1 : Matrix (T × I) (T × I) ℚ) *
          token T (powerMat (polar d c) N) * asRat (L j)) =
          token T (1 : Matrix (I × I) (I × I) ℚ) := by
  intro I
  constructor
  · intro hm
    have h : IntegralRecovery d c N m := by
      by_cases hn : 1 ≤ N
      · exact (integerAllPowers d N hd hn c m Unit).2.mpr hm
      · exact (exactExceptFourth Unit d N m c hd (by omega)).2.mpr hm
    obtain ⟨A,L,h⟩ := h
    obtain ⟨W,M,hw⟩ := word_extract d N c
    let K := kronecker (1 : Matrix I I ℤ) W
    let D := ∑ j, kronecker (asRat (A j * W)) (1 : Matrix I I ℚ) *
      powerMat (polar d c) N * asRat (M * L j)
    have hKD : asRat K * D = 1 := by
      have e : (∑ j, kronecker (asRat (A j)) (1 : Matrix I I ℚ) *
          asRat (flat (words (block d c) N)) * asRat (L j)) = 1 := h ℚ
      rw [hw] at e
      unfold K D
      rw [rat_kronecker,kron_rat_one,Matrix.mul_sum,← e]
      apply Finset.sum_congr rfl
      intro j _
      simp only [rat_mul, ← Matrix.mul_assoc, commuteExtraction]
    -- Move the second extraction factor to the output without dividing in ℤ.
    have e := mul_eq_one_comm.mp hKD
    unfold D at e
    rw [Matrix.sum_mul] at e
    refine ⟨fun j => A j * W,fun j => M * L j * K,?_⟩
    intro T _ _
    have et := congrArg (token T) e
    rw [tok_sum] at et
    rw [← et]
    apply Finset.sum_congr rfl
    intro j _
    rw [tok_out,tok_out,tok_in,rat_kronecker,kron_rat_one,rat_mul (M * L j) K]
    simp only [kronecker,Matrix.one_kronecker_one,Matrix.mul_assoc]
  · rintro ⟨A,L,h⟩
    apply site_lower (T:=Unit)
    refine ⟨fun j => kronecker (1 : Matrix Unit Unit ℤ) (A j),1,L,?_⟩
    rw [kron_rat_one]
    exact h Unit
end IntegralSlices
