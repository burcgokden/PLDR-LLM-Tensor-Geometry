module

public import RealCore.Square.AllPowers
public import RealCore.Rate
public import RealCore.OneCopy

@[expose] public section
noncomputable section
open Matrix

open PLDR.Wires PLDR.Wires.Slices Filter Topology
open scoped Kronecker
namespace PLGACover

/-- For either projection there is one second-input matrix B whose tensor powers work at every
copy count N, with signed permutations at the first input and a common token identity. -/
theorem recovery {K : Type} [Fintype K] [DecidableEq K]
    (h : 3 ≤ Fintype.card (Option K)) (centered : Bool) :
    let d : ℝ := Fintype.card (Option K)
    let rank : ℝ := d*(d+1)/2 - (if centered then 1 else 0)
    let P : Mat (Option K) := if centered then centering (Option K) else 1
    ∃ B, ∀ N : ℕ, TokenRecovery (power (blockSlices (polar P)) N)
      ((rank/d^2)^N) (secondPower B N) := by
  exact polar_token_recovery h centered

/-- The output rank is the Nth power of the unordered pair count, reduced by one before
exponentiation for centering. -/
theorem sliceRank {K : Type} [Fintype K] [DecidableEq K] (h3 : 3 ≤ Fintype.card (Option K)) (c : Bool) (N : ℕ) :
    let d := Fintype.card (Option K)
    let P : Mat (Option K) := if c then centering (Option K) else 1
    (power (blockSlices (polar P)) N).rank =
      ((d+1).choose 2 - (if c then 1 else 0)) ^ N := by
  exact polar_rank h3 c N

/-- For nonempty tokens, every recovery obeys the output rank inequality, even when the two
input legs are processed jointly. -/
theorem necessaryLabels {K : Type} [Fintype K] [DecidableEq K] {S J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype J] [DecidableEq J] (h3 : 3 ≤ Fintype.card (Option K)) (c : Bool) (N : ℕ) :
    let d := Fintype.card (Option K)
    let W := Fin N → Option K
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    ∀ (F : Matrix ((S × W) × (S × W)) ((S × J × W) × (S × W)) ℝ)
      (L : Matrix (W × W) (J × (W × W)) ℝ),
      F * tokenBlocks (1 : Mat S) (attachWire J X) * Lᵀ =
        tokenBlocks (1 : Mat S) (blockSlices (full W)) →
      (d^N)^2 ≤ Fintype.card J * ((d+1).choose 2 - (if c then 1 else 0))^N := by
  exact sharp_cut h3 c N

/-- The minimum over all separate input maps and output maps has binary cost per copy
converging to log base two of d squared over r. Each copy can have any fixed nonempty token
alphabet. -/
theorem optimalRate (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (h3 : 3 ≤ Fintype.card (Option K)) (c : Bool) :
    let d : ℝ := Fintype.card (Option K)
    let r : ℝ := d*(d+1)/2 - (if c then 1 else 0)
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let m := fun n => minimumLabels (Fin n → S) (power (blockSlices (polar P)) n)
    Tendsto (fun n => Real.logb 2 (m n) / (n:ℝ)) atTop (𝓝 (Real.logb 2 (d^2/r))) := by
  exact optimal_rate S h3 c

/-- At least two labels are necessary in the one-copy feature problem, even allowing a joint
input map and arbitrary projection matrix. -/
theorem oneFails {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] (P : Mat I) (F L : Mat (I × I)) :
    F * blockSlices (polar P) * Lᵀ ≠ blockSlices (full I) := by
  exact OneCopy.one_fails P F L

/-- For either ordinary or centered one-copy features, two labels suffice with the second input
unchanged. -/
theorem twoSuffice {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] (P : Mat I) (hp : P = 1 ∨ P = centering I) :
    ∃ (A : Bool → Mat I) (L : Matrix (I × I) (Bool × (I × I)) ℝ),
      (selectFirst A ⊗ₖ (1 : Mat I)) * attachWire Bool (blockSlices (polar P)) *
        Lᵀ = blockSlices (full I) := by
  exact OneCopy.two_exist P hp

/-- Any integer site solution on the rational tensor gives a real restriction with the same number of labels, including arbitrary token mixing. -/
theorem extendScalars (S : Type) [Fintype S] [DecidableEq S]
    {K : Type} [Fintype K] [DecidableEq K] (d N m : ℕ) (c : Bool)
    (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.SiteRecovery S d c N m) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    possible S X m := by
  exact ScalarExtension.upper hw h

/-- For both forms and all powers, the real minimum is the stated ceiling or one more. A site solution exists at the upper endpoint. -/
theorem finiteBounds (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    l ≤ minimumLabels S X ∧ minimumLabels S X ≤ l+1 ∧ possible S X (l+1) := by
  intro P X l
  have h := (IntegralSlices.within_one hd c N).sites S
  have eq : l = IntegralSlices.ceiling d c N := (ScalarExtension.ceil_real d N c).symm
  rw [eq]
  have a := ScalarExtension.bounds hd hw h
  exact ⟨a.1,a.2,ScalarExtension.upper hw h⟩

/-- Throughout the explicit arithmetic range, the unrestricted minimum equals the ceiling and every larger dimension is feasible. -/
theorem exactMinimum (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.exactRange d c N) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  intro P X l
  have eq : l = IntegralSlices.ceiling d c N := (ScalarExtension.ceil_real d N c).symm
  rw [eq]
  exact ⟨(ScalarExtension.exact_min S hd hw h 0).1,
    fun m => (ScalarExtension.exact_min S hd hw h m).2⟩

/-- For every feature width and either projection, the one-copy unrestricted minimum is two, and the two-copy minimum equals the ceiling. -/
theorem firstAndSecond (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := blockSlices (polar P)
    minimumLabels (Fin 1 → S) (power X 1) = 2 ∧
      minimumLabels (Fin 2 → S) (power X 2) = ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^2⌉₊ := by
  exact ⟨ScalarExtension.one (Fin 1 → S) hd hw c,
    (exactMinimum (Fin 2 → S) d 2 c hd hw (Or.inl (by decide))).1⟩

/-- The unrestricted real minimum is exact whenever the two rectangular tests pass, even if the integral recurrence does not apply. -/
theorem blockMinimum (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.blockRange d c N) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  have r := ScalarExtension.by_blocks S d N c hd hw (.inr h)
  intro P X l
  have eq : l = IntegralSlices.ceiling d c N := (ScalarExtension.ceil_real d N c).symm
  rw [eq]
  exact r

/-- Both forms attain the ceiling through power 11 at every width and through power 256 at widths 3 to 64. -/
theorem finiteWindow (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : (d+2 ≤ 64 ∧ N ≤ 256) ∨ N ≤ 11) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  have r := ScalarExtension.all_window S d N c hd hw h
  intro P X l
  have eq : l = IntegralSlices.ceiling d c N := (ScalarExtension.ceil_real d N c).symm
  rw [eq]
  exact r

/-- The ceiling is the exact minimum at every tensor power for both projections. -/
theorem allPowers (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  have r := ScalarExtension.all_powers S d N c hd hw
  intro P X l
  have eq : l = IntegralSlices.ceiling d c N := (ScalarExtension.ceil_real d N c).symm
  rw [eq]
  exact r

end PLGACover
