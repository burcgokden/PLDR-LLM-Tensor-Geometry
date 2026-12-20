module

public import Mathlib

@[expose] public section
noncomputable section
open Matrix

/-! The columns of a query array are features. The normalization acts
on each row with the same gain and shift vectors. The squared-distance
array delta uses the two diagonal entries and the mutual inner product. -/
namespace PLDR
variable {I S : Type} [Fintype I] [Fintype S]
def mean (x : I → ℝ) := (∑ i, x i) / (Fintype.card I : ℝ)
def center (x : I → ℝ) (i : I) := x i - mean x
def sq (x : I → ℝ) := ∑ i, (x i)^2
def gram (Q : S → I → ℝ) (i j : I) := ∑ t, Q t i * Q t j
def diag (D : I → I → ℝ) (i : I) := D i i
-- Keep the two source modules’ distinct instance witnesses. Otherwise Lean
-- shares this proof across sections and changes the exported definition.
set_option linter.auxLemma false in
@[local instance high] lemma delta._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def delta (D : I → I → ℝ) (i j : I) := D i i + D j j - 2 * D i j
def denom (ε : ℝ) (x : I → ℝ) :=
  Real.sqrt (sq x / (Fintype.card I : ℝ) + ε)
def radial (ε : ℝ) (x : I → ℝ) (i : I) := x i / denom ε x
def normalize (ε : ℝ) (γ β x : I → ℝ) (i : I) :=
  γ i * radial ε (center x) i + β i
def normalized (ε : ℝ) (γ β : I → ℝ) (D : I → I → ℝ) :=
  fun i => normalize ε γ β (D i)
def AtMostOneZero (γ : I → ℝ) : Prop :=
  ∀ i j, γ i = 0 → γ j = 0 → i = j
def Offset (D E : I → I → ℝ) := ∃ c : ℝ, ∀ i j, E i j = D i j + c
def Wires.centering (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1 / (Fintype.card I : ℝ)
end PLDR

open PLDR
namespace PLDRAffine
variable {I : Type} [Fintype I]
def Penrose (K G : Matrix I I ℝ) : Prop :=
  K * G * K = K ∧ G * K * G = G ∧ (K * G)ᵀ = K * G ∧ (G * K)ᵀ = G * K
end PLDRAffine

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
  sorry

/-- At fixed query length, a normalized observation identifies the Gram precisely when the
centered query matrix has full row rank. The query factor itself need not be unique. -/
theorem fixedLength {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [Nonempty I] (Q : Matrix S I ℝ) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    (∀ T : Matrix S I ℝ, normalized ε γ β (gram Q) = normalized ε γ β (gram T) →
      gram Q = gram T) ↔ (Q * Wires.centering I).rank = Fintype.card S := by
  sorry

/-- Any two different zero gains admit a pair of length-one queries with identical observations
but squared distances zero and four. -/
theorem missingPair {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (ε : ℝ) (γ β : I → ℝ) (hi : γ i = 0) (hj : γ j = 0) :
    ∃ Q R : Unit → I → ℝ,
      normalized ε γ β (gram Q) = normalized ε γ β (gram R) ∧
      delta (gram Q) i j = 0 ∧ delta (gram R) i j = 4 := by
  sorry

/-- Distance identifiability for every length-one pair characterizes the allowed gain patterns. -/
theorem gainThreshold {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {ε : ℝ} (he : 0 < ε) (γ β : I → ℝ) :
    AtMostOneZero γ ↔ ∀ Q R : Unit → I → ℝ,
      normalized ε γ β (gram Q) = normalized ε γ β (gram R) →
        delta (gram Q) = delta (gram R) := by
  sorry

/-- At length at least the number of features, every query admits a different Gram at that same
length and with the same observation. -/
theorem longCollision {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {S : Type} [Fintype S] (Q : Matrix S I ℝ)
    (hlen : Fintype.card I ≤ Fintype.card S) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    ∃ T : Matrix S I ℝ, normalized ε γ β (gram Q) = normalized ε γ β (gram T) ∧
      gram Q ≠ gram T := by
  sorry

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
  sorry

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
  sorry

end PLDRAffine

end

noncomputable section
open Matrix Finset Filter Topology

namespace PLDR
variable {I : Type} [Fintype I]
/-- Squared Euclidean distance between rows. -/
def distSq (x y : I → ℝ) := sq (fun i => x i - y i)
end PLDR

namespace PLGAStability
open Matrix Finset Filter Topology
open PLDR
variable {I : Type} [Fintype I] [Nonempty I] {ε m : ℝ}

/-- Distance of the normalized mean square from one. -/
def margin (ε : ℝ) (x : I → ℝ) := 1 - PLDR.sq (radial ε x) / Fintype.card I

/-- Squared gain stretches of centered unit vectors. -/
def gainSet (γ : I → ℝ) :=
  {q : ℝ | ∃ v : I → ℝ, ∑ i, v i = 0 ∧ PLDR.sq v = 1 ∧
    q = PLDR.sq (fun i => γ i * v i)}

/-- Least stretch of the coordinate gain on centered directions. -/
def kappa (γ : I → ℝ) := Real.sqrt (sInf (gainSet γ))

/-- All but at most one absolute gain are bounded below by g. -/
def GainFloor (γ : I → ℝ) (g : ℝ) := ∃ j, ∀ i, i ≠ j → g ≤ |γ i|

/-- In the original coordinates, p is √d times the centered Schur vector.
The kernel equation is D(1-p)=0. -/
def Witness (D : I → I → ℝ) (p : I → ℝ) (τ : ℝ) :=
  ∑ i, p i = 0 ∧ PLDR.sq p ≤ Fintype.card I * τ^2 ∧
  ∀ i, ∑ j, D i j * (1 - p j) = 0

/-- Sum of the squared row norms. -/
def energy (D : I → I → ℝ) := ∑ i, PLDR.sq (D i)
/-- Remove the constant component of each row. -/
def centered (D : I → I → ℝ) := fun i => center (D i)
/-- Entrywise symmetry of a square array. -/
def symm (D : I → I → ℝ) := ∀ i j, D i j = D j i

variable {S : Type} [Fintype S] {Q R : Matrix S I ℝ} {τ : ℝ} {γ β p q : I → ℝ}

/-- Frobenius norm of a square array. -/
def frob (D : I → I → ℝ) := Real.sqrt (energy D)

/-- Uniform lower bound on all row margins after centering. -/
def Margin (ε m : ℝ) (D : I → I → ℝ) := ∀ i, m ≤ margin ε (center (D i))

omit [Nonempty I] in
theorem gain_floor [Nontrivial I] {γ : I → ℝ} {g : ℝ} (hg : 0 < g)
    (hf : GainFloor γ g) : g / Real.sqrt (Fintype.card I) ≤ kappa γ := by
  sorry

omit [Nonempty I] in
theorem unit_gain [Nontrivial I] : kappa (fun _ : I => 1) = 1 := by
  sorry

theorem completion {D E : I → I → ℝ} {p q : I → ℝ} {τ : ℝ}
    (hd : symm D) (he : symm E) (hp : Witness D p τ) (hq : Witness E q τ) :
    energy (D-E) ≤ (2 + 4*τ^2 + τ^4) * energy (centered (D-E)) := by
  sorry

theorem sharp (he : 0 < ε) (hm : 0 < m)
    (hp : Witness (gram Q) p τ) (hq : Witness (gram R) q τ)
    (hd : Margin ε m (gram Q)) (hf : Margin ε m (gram R))
    (hk : 0 < kappa γ) (β : I → ℝ) :
    frob (gram Q - gram R) ≤
      Real.sqrt (2+4*τ^2+τ^4) * Real.sqrt ε / (kappa γ * Real.sqrt (m^3)) *
        frob (normalized ε γ β (gram Q) - normalized ε γ β (gram R)) := by
  sorry

omit [Nonempty I] in
theorem stability [Nontrivial I] {g : ℝ} (he : 0 < ε) (hm : 0 < m)
    (hp : Witness (gram Q) p τ) (hq : Witness (gram R) q τ)
    (hd : Margin ε m (gram Q)) (hf : Margin ε m (gram R))
    (hg : 0 < g) (hγ : GainFloor γ g) (β : I → ℝ) :
    frob (gram Q - gram R) ≤
      Real.sqrt (2+4*τ^2+τ^4) * Real.sqrt (Fintype.card I * ε) / (g * Real.sqrt (m^3)) *
        frob (normalized ε γ β (gram Q) - normalized ε γ β (gram R)) := by
  sorry

theorem certificate [DecidableEq I] (Q : Matrix S I ℝ)
    (hr : (Q * Wires.centering I).rank = Fintype.card S) :
    ∃ p τ, Witness (gram Q) p τ := by
  sorry

/-- One-row feature family with mean a and centered part (t, −t). -/
def family (a t : ℝ) : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ => ![a+t,a-t]
/-- Feature Gram matrix of the one-row family. -/
def D (a t : ℝ) := PLDR.gram (family a t)
/-- Normalized observation at unit epsilon, unit gain and zero offset. -/
def U (a t : ℝ) := normalized 1 (fun _ => 1) (fun _ => 0) (D a t)

theorem unique (a : ℝ) {t : ℝ} (ht : 0 < t) (T : Matrix Unit (Fin 2) ℝ)
    (h : normalized 1 (fun _ => 1) (fun _ => 0) (PLDR.gram T) = U a t) :
    PLDR.gram T = D a t := by
  sorry

theorem inverse_square :
    Tendsto (fun t : ℝ => t^2 * frob (D 2 (t/2) - D 1 t) / frob (U 2 (t/2) - U 1 t))
      (𝓝[>] 0) (𝓝 4) := by
  sorry

theorem margin_limit (a k : ℝ) (i : Fin 2) :
    Tendsto (fun t : ℝ => margin 1 (center (D a (k*t) i))) (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- Largest eigenvalue in the two component estimate, with the exact zero-radius case. -/
def factor (τ : ℝ) : ℝ :=
  if τ = 0 then 1 else
    (3 + 4*τ^2 + τ^4 + Real.sqrt ((1 + 4*τ^2 - τ^4)^2 + 16*τ^6)) / 2

theorem factor_lt (τ : ℝ) : factor τ < 2+4*τ^2+τ^4 := by
  sorry

theorem optimal_completion {D E : I → I → ℝ} {p q : I → ℝ} {τ : ℝ}
    (hd : symm D) (he : symm E) (hp : Witness D p τ) (hq : Witness E q τ) :
    energy (D-E) ≤ factor τ * energy (centered (D-E)) := by
  sorry

theorem factor_le {τ B : ℝ}
    (bound : ∀ (a t : ℝ) (p q : Fin 2 → ℝ), Witness (D |τ| 1) p τ → Witness (D a t) q τ →
      energy (D |τ| 1 - D a t) ≤ B * energy (centered (D |τ| 1 - D a t))) :
    factor τ ≤ B := by
  sorry

theorem improved (he : 0 < ε) (hm : 0 < m)
    (hp : Witness (PLDR.gram Q) p τ) (hq : Witness (PLDR.gram R) q τ)
    (hd : Margin ε m (PLDR.gram Q)) (hf : Margin ε m (PLDR.gram R))
    (hk : 0 < kappa γ) (β : I → ℝ) :
    frob (PLDR.gram Q - PLDR.gram R) ≤
      Real.sqrt (factor τ) * Real.sqrt ε / (kappa γ * Real.sqrt (m^3)) *
        frob (normalized ε γ β (PLDR.gram Q) - normalized ε γ β (PLDR.gram R)) := by
  sorry

end PLGAStability
