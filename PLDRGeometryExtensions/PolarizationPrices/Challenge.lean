module

public import Mathlib

@[expose] public section
noncomputable section
open Matrix

/-! The rows of a slice matrix pair the two input coordinates. Columns
index the output. The Kronecker products specify the allowed local maps.
Option K singles out one of d features. In the centered case the array
multiplies each symmetric output by the mean-removal projector. -/
open scoped Kronecker
namespace PLDR.Wires
variable {S I J K O : Type}
abbrev Mat (I : Type) := Matrix I I ℝ
abbrev Block (I K : Type) := I → I → Matrix K K ℝ
def wire [DecidableEq I] (P : Matrix K K ℝ) : Block I K :=
  fun a i => if i = a then P else 0
section
variable [DecidableEq I]
def swapped (P : Matrix I I ℝ) : Block I I :=
  fun a i => Matrix.of fun j b => if i = b then P j a else 0
-- Keep the two source modules’ distinct instance witnesses. Otherwise Lean
-- shares this proof across sections and changes the exported definition.
set_option linter.auxLemma false in
@[local instance high] lemma mid._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def mid (X Y : Block I I) := fun a i =>
  Matrix.of fun j b => (X a i j b + Y a i j b) / 2
abbrev full (I : Type) [DecidableEq I] : Block I I := wire (1 : Mat I)
abbrev polar (P : Mat I) := mid (wire P) (swapped P)
def centering (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1 / (Fintype.card I : ℝ)
end
def blockSlices (X : Block I I) : Matrix (I × I) (I × I) ℝ :=
  Matrix.of fun ab ij => X ab.1 ij.1 ij.2 ab.2
def attachWire (J : Type) [DecidableEq J] (X : Matrix (I × I) O ℝ) :
    Matrix ((J × I) × I) (J × O) ℝ :=
  Matrix.of fun row col =>
    if row.1.1 = col.1 then X (row.1.2, row.2) col.2 else 0
def selectFirst (A : J → Mat I) : Matrix I (J × I) ℝ :=
  Matrix.of fun i ja => A ja.1 i ja.2
abbrev PairMatrix (I : Type) := Matrix (I × I) (I × I) ℝ
abbrev Signed (I : Type) := Equiv.Perm I × (I → Bool)
def polarity (b : Bool) : ℝ := if b then -1 else 1
section
variable [DecidableEq I]
def firstAction (g : Signed I) : Mat I :=
  Matrix.of fun i j => if j = g.1 i then polarity (g.2 i) else 0
end
namespace Slices
def power (X : PairMatrix I) (N : ℕ) : PairMatrix (Fin N → I) :=
  Matrix.of fun x y => ∏ i, X (x.1 i, x.2 i) (y.1 i, y.2 i)
def secondPower (B : Mat I) (N : ℕ) : Mat (Fin N → I) :=
  Matrix.of fun x y => ∏ i, B (x i) (y i)
end Slices
def tokenBlocks (T : Mat S) (X : Matrix (I × J) O ℝ) :
    Matrix ((S × I) × (S × J)) O ℝ :=
  Matrix.of fun p o => T p.1.1 p.2.1 * X (p.1.2, p.2.2) o
/- Natural logarithm and ceiling in the natural numbers. A list allows
repeated signed permutations. Its index is available to input one and
the output. The output map L precedes the choice of token type W. -/
variable [Fintype I]
def TokenRecovery [DecidableEq I] (X : PairMatrix I) (p : ℝ) (B : Mat I) : Prop :=
  ∃ g : List (Signed I), g.length = ⌈(1 + Real.log (Fintype.card (I × I))) / p⌉₊ ∧
    ∃ L : Matrix (I × I) (Fin g.length × (I × I)) ℝ,
      ∀ (W : Type) [Fintype W] [DecidableEq W],
        (((1 : Mat W) ⊗ₖ selectFirst (firstAction ∘ g.get)) ⊗ₖ ((1 : Mat W) ⊗ₖ B)) *
          tokenBlocks (1 : Mat W) (attachWire (Fin g.length) X) * Lᵀ =
          tokenBlocks (1 : Mat W) (blockSlices (full I))
variable [DecidableEq I]
def possible (W : Type) [Fintype W] [DecidableEq W] (X : PairMatrix I) (m : ℕ) : Prop :=
  ∃ (A : Matrix (W × I) (W × Fin m × I) ℝ) (B : Mat (W × I))
    (L : Matrix (I × I) (Fin m × (I × I)) ℝ),
    (A ⊗ₖ B) * tokenBlocks (1 : Mat W) (attachWire (Fin m) X) * Lᵀ =
      tokenBlocks (1 : Mat W) (blockSlices (full I))
def minimumLabels (W : Type) [Fintype W] [DecidableEq W] (X : PairMatrix I) : ℕ :=
  sInf {m | possible W X m}
end PLDR.Wires

open PLDR.Wires PLDR.Wires.Slices Filter Topology
open scoped Kronecker
namespace IntegralSlices
abbrev Index (d : ℕ) := Fin (d+2)
abbrev Cell (d : ℕ) := Index d × Index d
def count (d : ℕ) (c : Bool) : ℕ := (d+2)*(d+3)/2 - (if c then 1 else 0)

def ceiling (d : ℕ) (c : Bool) (N : ℕ) : ℕ :=
  ((d+2)^N * (d+2)^N + count d c ^ N - 1) / count d c ^ N

def polar (d : ℕ) (c : Bool) : Matrix (Cell d) (Cell d) ℚ :=
  Matrix.of fun p q =>
    let x := p.1
    let y := p.2
    let i := q.1
    let j := q.2
    ((if x = i then (if y = j then 1 else 0) - (if c then (1:ℚ)/(d+2 : ℕ) else 0) else 0) +
     (if y = i then (if x = j then 1 else 0) - (if c then (1:ℚ)/(d+2 : ℕ) else 0) else 0)) / 2

variable {I J O : Type}

def asRat (X : Matrix I J ℤ) : Matrix I J ℚ := X.map (Int.castRingHom ℚ)

def powerMat (X : Matrix (I × I) O ℚ) (N : ℕ) :
    Matrix ((Fin N → I) × (Fin N → I)) (Fin N → O) ℚ :=
  Matrix.of fun (x,y) a => ∏ i, X (x i,y i) (a i)

def token (T : Type) [DecidableEq T] {R : Type} [Zero R] (X : Matrix (I × I) O R) :
    Matrix ((T × I) × (T × I)) O R :=
  Matrix.of fun ((s,x),(t,y)) a => if s = t then X (x,y) a else 0

def SiteRecovery (T : Type) [Fintype T] [DecidableEq T] (d : ℕ) (c : Bool) (N m : ℕ) : Prop :=
  let I := Fin N → Index d
  ∃ (A : Fin m → Matrix (T × I) (T × I) ℤ)
    (B : Matrix (T × I) (T × I) ℤ)
    (L : Fin m → Matrix (Fin N → Cell d) (I × I) ℤ),
    (∑ j, kronecker (asRat (A j)) (asRat B) * token T (powerMat (polar d c) N) *
      asRat (L j)) = token T (1 : Matrix (I × I) (I × I) ℚ)

def partialRows (d m : ℕ) : ℕ :=
  if m ≤ 1 then m else m*(d+3)/2 -
    (if (d+2)%2 = 0 ∧ m%2 = 1 ∧ 5 ≤ m then 2 else 1)

def grow (d : ℕ) (c : Bool) (m : ℕ) : ℕ :=
  if c then m/(d+2)*count d true + partialRows d (m%(d+2))
  else m*(d+3)/2

def boost (d : ℕ) (c : Bool) (m : ℕ) : ℕ :=
  if 5 ≤ m then max (grow d c m) (grow d c (m-3) + grow d c 3) else grow d c m

def fits (d N : ℕ) (c : Bool) : Prop :=
  2 ≤ ceiling d c N ∧ (d+2)^N ≤ (boost d c)^[N] (ceiling d c N)
namespace Three
def advance (s : ℕ × Bool) : ℕ × Bool :=
  (grow 1 true s.1 + (if s.2 then 1 else 0), decide (s.1%3 = 1))
end Three

def transferStep (d : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  (boost d true s.1 + (if s.2 then 1 else 0),
    decide (4 ≤ s.1 ∧ boost d true s.1 = d+2+boost d true (s.1-2)))

def transferFits (d N : ℕ) : Prop :=
  2 ≤ d ∧ 2 ≤ ceiling d true N ∧
  (d+2)^N ≤ ((transferStep d)^[N] (ceiling d true N,false)).1

def exactRange (d : ℕ) (c : Bool) (N : ℕ) : Prop :=
  N ≤ 3 ∨ ceiling d c N = 2^N ∨ fits d N c ∨
  (c = false ∧ (d+2)%2 = 1) ∨
  (c = true ∧ (transferFits d N ∨
    (d = 1 ∧ (N ≤ 11 ∨ (2 ≤ ceiling 1 true N ∧
      3^N ≤ (Three.advance^[N] (ceiling 1 true N,false)).1)))))

/-- Arithmetic hypotheses for the two rectangular blocks.
Here d+2 is the feature width and k counts internal rows. -/
def blockFit (d : ℕ) (c : Bool) (i j k : ℕ) : Prop :=
  let w := d+2
  let a := w * (w - 2*(if c then 1 else 0))
  let r := count d c
  k*w^i ≤ ceiling d c (i+j)*r^i ∧ w^i*(2*r) ≤ k*a ∧
    w^(i+j)*w^j ≤ k*r^j ∧ w^j*(2*r) ≤ w^(i+j)*a

def blockRange (d : ℕ) (c : Bool) (N : ℕ) : Prop :=
  ∃ i j k, N = i+j ∧ blockFit d c i j k

end IntegralSlices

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
  sorry

/-- The output rank is the Nth power of the unordered pair count, reduced by one before
exponentiation for centering. -/
theorem sliceRank {K : Type} [Fintype K] [DecidableEq K] (h3 : 3 ≤ Fintype.card (Option K)) (c : Bool) (N : ℕ) :
    let d := Fintype.card (Option K)
    let P : Mat (Option K) := if c then centering (Option K) else 1
    (power (blockSlices (polar P)) N).rank =
      ((d+1).choose 2 - (if c then 1 else 0)) ^ N := by
  sorry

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
  sorry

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
  sorry

/-- At least two labels are necessary in the one-copy feature problem, even allowing a joint
input map and arbitrary projection matrix. -/
theorem oneFails {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] (P : Mat I) (F L : Mat (I × I)) :
    F * blockSlices (polar P) * Lᵀ ≠ blockSlices (full I) := by
  sorry

/-- For either ordinary or centered one-copy features, two labels suffice with the second input
unchanged. -/
theorem twoSuffice {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] (P : Mat I) (hp : P = 1 ∨ P = centering I) :
    ∃ (A : Bool → Mat I) (L : Matrix (I × I) (Bool × (I × I)) ℝ),
      (selectFirst A ⊗ₖ (1 : Mat I)) * attachWire Bool (blockSlices (polar P)) *
        Lᵀ = blockSlices (full I) := by
  sorry

/-- Any integer site solution on the rational tensor gives a real restriction with the same number of labels, including arbitrary token mixing. -/
theorem extendScalars (S : Type) [Fintype S] [DecidableEq S]
    {K : Type} [Fintype K] [DecidableEq K] (d N m : ℕ) (c : Bool)
    (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.SiteRecovery S d c N m) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    possible S X m := by
  sorry

/-- For both forms and all powers, the real minimum is the stated ceiling or one more. A site solution exists at the upper endpoint. -/
theorem finiteBounds (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    l ≤ minimumLabels S X ∧ minimumLabels S X ≤ l+1 ∧ possible S X (l+1) := by
  sorry

/-- Throughout the explicit arithmetic range, the unrestricted minimum equals the ceiling and every larger dimension is feasible. -/
theorem exactMinimum (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.exactRange d c N) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  sorry

/-- For every feature width and either projection, the one-copy unrestricted minimum is two, and the two-copy minimum equals the ceiling. -/
theorem firstAndSecond (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := blockSlices (polar P)
    minimumLabels (Fin 1 → S) (power X 1) = 2 ∧
      minimumLabels (Fin 2 → S) (power X 2) = ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^2⌉₊ := by
  sorry

/-- The unrestricted real minimum is exact whenever the two rectangular tests pass, even if the integral recurrence does not apply. -/
theorem blockMinimum (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.blockRange d c N) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  sorry

/-- Both forms attain the ceiling through power 11 at every width and through power 256 at widths 3 to 64. -/
theorem finiteWindow (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : (d+2 ≤ 64 ∧ N ≤ 256) ∨ N ≤ 11) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  sorry

/-- The ceiling is the exact minimum at every tensor power for both projections. -/
theorem allPowers (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) :
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    let l := ⌈(((d+2 : ℕ) : ℝ)^2 / (IntegralSlices.count d c : ℝ))^N⌉₊
    minimumLabels S X = l ∧ ∀ m, possible S X m ↔ l ≤ m := by
  sorry

end PLGACover

end

noncomputable section
open Matrix Finset Filter Topology

namespace IntegralSlices
/-- Unordered pairs with repetition. Centering removes only the distinguished loop. -/
abbrev Slot (d : ℕ) (c : Bool) :=
  {p : Sym2 (Index d) // ¬(c = true ∧ p = s(0,0))}
end IntegralSlices

namespace PLGAPrice
variable {E A B C K I : Type}
open scoped Classical
open Real
/-- Real coefficient array on three sites. -/
abbrev Tri (A B C : Type) := A → B → C → ℝ

/-- The supplied finite family enumerates the nonzero entries. -/
def support (F : Tri A B C) (x : E → A) (y : E → B) (z : E → C) :=
  ∀ i j k, F i j k ≠ 0 ↔ ∃ r, x r = i ∧ y r = j ∧ z r = k

/-- Tensor powers regrouped into three words. -/
def power (F : Tri A B C) (n : ℕ) :
    Tri (Fin n → A) (Fin n → B) (Fin n → C) :=
  fun i j k => ∏ l, F (i l) (j l) (k l)

/-- Attach independent matching indices, with X opposite the first site, Y opposite the second and Z opposite the third. -/
def wires (F : Tri A B C) (X Y Z : Type) :
    Tri (A × Z × Y) (B × Z × X) (C × Y × X) :=
  fun i j k => if i.2.1 = j.2.1 ∧ i.2.2 = k.2.1 ∧ j.2.2 = k.2.2 then F i.1 j.1 k.1 else 0

/-- The local laws used of a calibrated price on three sites, measured in natural
logarithmic units. The wire joining sites i,j costs the sum of their coefficients. -/
structure Price (a b c : ℝ) where
  H : {I J L : Type} → Tri I J L → ℝ
  positive : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  power_law : ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (F : Tri I J L) (n : ℕ), H (power F n) = n * H F
  select : ∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (F : Tri I J L) (p : U → I) (q : V → J) (r : W → L),
      H (fun i j k => F (p i) (q j) (r k)) ≤ H F
  diagonal : ∀ {I : Type} [Fintype I] [Nonempty I] (F : Tri I I I),
    (∀ i j k, F i j k ≠ 0 ↔ i = j ∧ i = k) → H F = (a+b+c)*log (Fintype.card I)
  attach : ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (F : Tri I J L) (_hf : ∃ i j k, F i j k ≠ 0)
    (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z],
    H (wires F X Y Z) = H F + (b+c)*log (Fintype.card X) + (a+c)*log (Fintype.card Y) +
      (a+b)*log (Fintype.card Z)
  local_maps : ∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (F : Tri I J L) (P : Matrix U I ℝ) (Q : Matrix V J ℝ) (R : Matrix L W ℝ),
    H (fun u v w => ∑ l, (∑ i, ∑ j, P u i * Q v j * F i j l) * R l w) ≤ H F

section
variable [Fintype E] [Fintype A]
/-- A nonnegative probability mass function of total mass one. -/
def law (p : E → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Pushforward of the edge probabilities under one coordinate map. -/
def marginal (p : E → ℝ) (f : E → A) (i : A) := ∑ e, if f e = i then p e else 0

/-- Shannon entropy in nats, with zero contribution from a zero mass. -/
def entropy (p : E → ℝ) := ∑ i, p i * (-log (p i))

end
open IntegralSlices
variable {d : ℕ} {c : Bool}
/-- Oriented pairs in the allowed support. -/
abbrev Edge (d : ℕ) (c : Bool) := {m : Cell d // ¬(c = true ∧ s(m.1,m.2) = s(0,0))}

/-- First endpoint. -/
def fst (e : Edge d c) := e.val.1
/-- Second endpoint. -/
def snd (e : Edge d c) := e.val.2
/-- Output letter obtained by forgetting orientation. -/
def pair (e : Edge d c) : Slot d c := ⟨s(fst e,snd e),e.property⟩

/-- Off-diagonal mass u on pairs touching zero and v on the others. Allowed loops have twice that mass. -/
def joint (d : ℕ) (c : Bool) (u v : ℝ) (i j : Index d) : ℝ :=
  if c=true ∧ i=0 ∧ j=0 then 0 else
  (if i=0 ∨ j=0 then u else v) * (1 + if i=j then 1 else 0)

/-- Restriction of the joint weights to allowed oriented pairs. -/
def orient (d : ℕ) (c : Bool) (u v : ℝ) (e : Edge d c) := joint d c u v (fst e) (snd e)

/-- Choose an allowed unordered pair uniformly and orient it fairly. -/
def uniformLaw (d : ℕ) (c : Bool) := orient d c (1/(2*count d c)) (1/(2*count d c))

end PLGAPrice

namespace PLGAPrice
open Real IntegralSlices
open scoped Classical
variable {E A B C : Type} {d : ℕ} {c : Bool}
/-- Dimension of the feature alphabet as a real number. -/
def width (d : ℕ) : ℝ := (d:ℝ)+2

/-- The proposed maximizing distribution for the centered support. -/
def optimalLaw (d : ℕ) :=
  orient d true (1/((width d)^2-1)) (1/(width d*(width d+1)))

/-- Endpoint probabilities for the proposed maximizing law. -/
def endpoint (d : ℕ) (i : Index d) : ℝ :=
  if i=0 then 1/(width d+1) else width d / ((width d)^2-1)

/-- Half the sum of all three marginal entropies in nats. -/
def objective (p : Edge d true → ℝ) :=
  (entropy (marginal p fst) + entropy (marginal p snd) + entropy (marginal p pair))/2

/-- Closed form for the optimal centered objective. -/
def bestValue (d : ℕ) :=
  log (width d^2-1) + log ((width d+1)/(2*width d))/2

/-- Real polarized Gram tensor for one token. -/
def feature (d : ℕ) (c : Bool) : Tri (Index d) (Index d) (Cell d) :=
  fun i j b => (polar d c (i,j) b : ℝ)

/-- Token contraction followed by symmetric polarization and optional right centering. -/
def gram (d : ℕ) (c : Bool) (T : Type) : Tri (T × Index d) (T × Index d) (Cell d) :=
  fun i j b => if i.1=j.1 then feature d c i.2 j.2 b else 0

end PLGAPrice

namespace PLGAPrice
open Real IntegralSlices
open scoped Classical
variable {E A B C : Type} {d : ℕ} {c : Bool}
/-- Logarithm to base two. -/
def bits (x : ℝ) := log x / log 2

/-- Flattening of the first site against the other two. -/
def cut (F : Tri A B C) : Matrix A (B × C) ℝ := Matrix.of fun a v => F a v.1 v.2

/-- Cyclic relabeling of sites. -/
def rotate (F : Tri A B C) : Tri B C A := fun j k i => F i j k

theorem tight_scalar [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    {F : Tri A B C} {a b c : ℝ} (P : Price a b c)
    (x : E → A) (y : E → B) (z : E → C) (h : support F x y z)
    (hi : Function.Injective fun e => (x e,y e,z e))
    (f : A → ℤ) (g : B → ℤ) (k : C → ℤ) (hf : Function.Injective f)
    (hg : Function.Injective g) (hk : Function.Injective k)
    (hs : ∀ e, f (x e)+g (y e)+k (z e)=0) (p : E → ℝ) (hp : law p) :
    a * entropy (marginal p x) + b * entropy (marginal p y) +
      c * entropy (marginal p z) ≤ P.H F := by
  sorry

theorem polarized_prices (P : Price (1/2) (1/2) (1/2)) (T : Type) [Fintype T] [Nonempty T]
    (hd : 1 ≤ d) (c : Bool) :
    bits ((Fintype.card T : ℝ) * count d c) <
      bits (Fintype.card T) + entropy (marginal (uniformLaw d c) fst) / log 2 + bits (count d c)/2 ∧
    bits (Fintype.card T) + entropy (marginal (uniformLaw d c) fst) / log 2 + bits (count d c)/2 ≤
      P.H (gram d c T) / log 2 ∧
    P.H (gram d c T) / log 2 ≤ bits ((Fintype.card T : ℝ) * width d^2) := by
  sorry

theorem centered_price (P : Price (1/2) (1/2) (1/2)) (T : Type) [Fintype T] [Nonempty T]
    (d : ℕ) :
    bits (Fintype.card T) + bits (width d^2-1) + bits ((width d+1)/(2*width d))/2 ≤
      P.H (gram d true T) / log 2 := by
  sorry

theorem centered_optimum (d : ℕ) :
    law (optimalLaw d) ∧
    (∑ e, (if fst e=0 ∨ snd e=0 then optimalLaw d e else 0)) = 2/(width d+1) ∧
    objective (optimalLaw d) = bestValue d ∧
    ∀ p : Edge d true → ℝ, law p → objective p ≤ bestValue d := by
  sorry

theorem flattening_price [Fintype A] [Fintype B] [Fintype C]
    (P : Price (1/2) (1/2) (1/2)) (F : Tri A B C) (h : ∃ i j k, F i j k ≠ 0) :
    bits (cut F).rank ≤ P.H F / log 2 ∧
    bits (cut (rotate F)).rank ≤ P.H F / log 2 ∧
    bits (cut (rotate (rotate F))).rank ≤ P.H F / log 2 := by
  sorry

end PLGAPrice
