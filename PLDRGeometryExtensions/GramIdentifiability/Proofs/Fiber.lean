module

public import Proofs.Completion

@[expose] public section
noncomputable section
open Matrix

open PLDR
namespace PLDRAffine

/-- Equality across possibly different query lengths is equivalent to a single offset shared by
every Gram entry. The equivalent geometric data are pairwise squared distances and the
centered diagonal. -/
theorem fiber {I S : Type} [Fintype I] [Fintype S] {T : Type} [Fintype T] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) {γ : I → ℝ} (hg : AtMostOneZero γ)
    (β : I → ℝ) (Q : S → I → ℝ) (R : T → I → ℝ) :
    (normalized ε γ β (gram Q) = normalized ε γ β (gram R) ↔ Offset (gram Q) (gram R)) ∧
    (Offset (gram Q) (gram R) ↔ delta (gram Q) = delta (gram R) ∧
      center (PLDR.diag (gram Q)) = center (PLDR.diag (gram R))) := by
  exact gram_fiber_one_zero he hg β Q R

/-- At fixed query length, a normalized observation identifies the Gram precisely when the
centered query matrix has full row rank. The query factor itself need not be unique. -/
theorem fixedLength {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [Nonempty I] (Q : Matrix S I ℝ) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    (∀ T : Matrix S I ℝ, normalized ε γ β (gram Q) = normalized ε γ β (gram T) →
      gram Q = gram T) ↔ (Q * Wires.centering I).rank = Fintype.card S := by
  exact fixed_length Q he hg β

/-- Any two different zero gains admit a pair of length-one queries with identical observations
but squared distances zero and four. -/
theorem missingPair {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (ε : ℝ) (γ β : I → ℝ) (hi : γ i = 0) (hj : γ j = 0) :
    ∃ Q R : Unit → I → ℝ,
      normalized ε γ β (gram Q) = normalized ε γ β (gram R) ∧
      delta (gram Q) i j = 0 ∧ delta (gram R) i j = 4 := by
  exact two_zero_gains i j hij ε γ β hi hj

/-- Distance identifiability for every length-one pair characterizes the allowed gain patterns. -/
theorem gainThreshold {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {ε : ℝ} (he : 0 < ε) (γ β : I → ℝ) :
    AtMostOneZero γ ↔ ∀ Q R : Unit → I → ℝ,
      normalized ε γ β (gram Q) = normalized ε γ β (gram R) →
        delta (gram Q) = delta (gram R) := by
  exact gain_threshold he γ β

/-- At length at least the number of features, every query admits a different Gram at that same
length and with the same observation. -/
theorem longCollision {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {S : Type} [Fintype S] (Q : Matrix S I ℝ)
    (hlen : Fintype.card I ≤ Fintype.card S) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    ∃ T : Matrix S I ℝ, normalized ε γ β (gram Q) = normalized ε γ β (gram T) ∧
      gram Q ≠ gram T := by
  exact long_collision Q hlen he hg β

/-- All clauses of the information theorem, including both failures of the converse implications. -/
theorem residualInput {I S T : Type} [Fintype I] [Fintype S] [Fintype T]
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
          let φ := fun z => PLDR.normalize η 0 b (prior z + pre (prior z))
          φ ∘ normalized ε γ β (gram X) = φ ∘ normalized ε γ β (gram Y))) ∧
    (¬ AtMostOneZero γ → ∃ X Y : Unit → I → ℝ,
      normalized ε γ β (gram X) = normalized ε γ β (gram Y) ∧
      ¬ Offset (gram X) (gram Y)) := by
  exact residual he γ β Q R

/-- The Moore-Penrose completion plus a nonnegative constant offset gives exactly the fixed-length fiber. Full row rank forces the offset to be zero. -/
theorem compatibleGrams {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [Nonempty I]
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
  exact classification Q he hg β

end PLDRAffine
