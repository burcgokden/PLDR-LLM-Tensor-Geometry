module

public import Mathlib

@[expose] public section
noncomputable section
open Matrix

/-! Index d has width d+2. A slot is an unordered feature pair, with
the (0,0) slot omitted exactly for c = true. Its basis slice is the
symmetric indicator of that pair, with diagonal coefficient one.
The Boolean in table chooses between the identity and the upward
row shift with zero padding. In tensor powers these Booleans form a
word of N bits, shared between the first input and the output. -/
namespace PLDR.Integral
variable {I : Type} [Fintype I]
def row (F : I → I → ℤ) (i : I) : ℤ := ∑ j, F i j
end PLDR.Integral
namespace IntegralSlices
abbrev Index (d : ℕ) := Fin (d+2)
abbrev Cell (d : ℕ) := Index d × Index d
abbrev Slot (d : ℕ) (c : Bool) :=
  {p : Sym2 (Index d) // ¬(c = true ∧ p = s(0,0))}
def table (d : ℕ) (c : Bool) : Matrix (Cell d) (Bool × Slot d c) ℤ :=
  Matrix.of fun (i,j) (b,k) =>
    if b then
      if h : i.val+1 < d+2 then
        (if s((⟨i.val+1,h⟩ : Index d), j) = k.val then 1 else 0)
      else 0
    else if s(i,j) = k.val then 1 else 0
variable {I J : Type}
def tensor (X : Matrix I J ℤ) (N : ℕ) : Matrix (Fin N → I) (Fin N → J) ℤ :=
  Matrix.of fun u v => ∏ i, X (u i) (v i)
end IntegralSlices

/-! The rational problem is stated on coefficient matrices. T can be the type
of token words. The integral presentation uses a slice for each box.
Only A and L see the shared label. -/
namespace IntegralSlices
section
variable {O I : Type}

abbrev Slice (O I : Type) := O → I → I → ℤ

def block (d : ℕ) (c : Bool) : Slice (Slot d c) (Index d) :=
  fun b i j => if s(i,j) = b.val then 1 else 0

def words (V : Slice O I) (N : ℕ) : Slice (Fin N → O) (Fin N → I) :=
  fun b i j => ∏ n, V (b n) (i n) (j n)

def count (d : ℕ) (c : Bool) : ℕ := (d+2)*(d+3)/2 - (if c then 1 else 0)

def ceiling (d : ℕ) (c : Bool) (N : ℕ) : ℕ :=
  ((d+2)^N * (d+2)^N + count d c ^ N - 1) / count d c ^ N

end
section
variable {I O J : Type}

def polar (d : ℕ) (c : Bool) : Matrix (Cell d) (Cell d) ℚ :=
  Matrix.of fun p q =>
    let x := p.1
    let y := p.2
    let i := q.1
    let j := q.2
    ((if x = i then (if y = j then 1 else 0) - (if c then (1:ℚ)/(d+2 : ℕ) else 0) else 0) +
     (if y = i then (if x = j then 1 else 0) - (if c then (1:ℚ)/(d+2 : ℕ) else 0) else 0)) / 2

def asRat (X : Matrix I J ℤ) : Matrix I J ℚ := X.map (Int.castRingHom ℚ)

def flat (V : Slice O I) : Matrix (I × I) O ℤ := Matrix.of fun (x,y) j => V j x y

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

def IntegralRecovery (d : ℕ) (c : Bool) (N m : ℕ) : Prop :=
  let I := Fin N → Index d
  ∃ (A : Fin m → Matrix I I ℤ) (L : Fin m → Matrix (Fin N → Slot d c) (I × I) ℤ),
    ∀ (R : Type) [CommRing R],
    (∑ j, kronecker ((A j).map (Int.castRingHom R)) (1 : Matrix I I R) *
      (flat (words (block d c) N)).map (Int.castRingHom R) *
        (L j).map (Int.castRingHom R)) = 1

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

end
section
variable {I J Q O : Type} [Fintype I]

def system (V : Slice O I) (A : J → Q → I → ℤ) : Matrix (Q × I) (J × O) ℤ :=
  Matrix.of fun r c => ∑ x, A c.1 r.1 x * V c.2 x r.2

def PrimeCover (d : ℕ) (c : Bool) (N m : ℕ) : Prop :=
  let I := Fin N → Index d
  ∃ A : Fin m → I → I → ℤ, ∀ p : ℕ, Nat.Prime p →
    ∃ Y : Matrix (Fin m × (Fin N → Slot d c)) (I × I) (ZMod p),
      (system (words (block d c) N) A).map (Int.castRingHom (ZMod p)) * Y = 1
end
namespace Three
def advance (s : ℕ × Bool) : ℕ × Bool :=
  (grow 1 true s.1 + (if s.2 then 1 else 0), decide (s.1%3 = 1))
end Three
end IntegralSlices

open Matrix
namespace IntegralSlices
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

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
def minorTest (M : Matrix I J ℤ) : Prop :=
  ∃ B : Matrix J I ℤ, (M*B).det ≠ 0 ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ (M*B).det.natAbs →
      ∃ Y : Matrix J I (ZMod p), M.map (Int.castRingHom (ZMod p)) * Y = 1
end
end IntegralSlices

namespace IntegralSlices.Pencil
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
def reduce (p : ℕ) (M : Matrix I J ℤ) := M.map (Int.castRingHom (ZMod p))

def good (p : ℕ) (M : Matrix I J ℤ) : Prop :=
  ∃ Y : Matrix J I (ZMod p), reduce p M * Y = 1

def chain {R : Type} [CommRing R] (A B : Matrix I J R) (l : ℕ) :
    Matrix (Fin (l+1) × I) (Fin l × J) R := Matrix.of fun a b =>
  (if a.1=b.1.castSucc then A a.2 b.2 else 0) + (if a.1=b.1.succ then B a.2 b.2 else 0)

def exceptions (B : Matrix I J ℤ) (Y : Matrix J I ℤ) : Finset ℕ :=
  ((Fintype.card I).factorial * (B*Y).det.natAbs).primeFactors

variable {O Q : Type} [Fintype O] [Fintype Q] [DecidableEq Q]

def Certificate (V : Slice O I) (J Q : Type) [Fintype J] [Fintype Q] [DecidableEq Q] : Prop :=
  ∃ (a b : J → Q → I → ℤ) (Y : Matrix (J × O) (Q × I) ℤ),
    ((system V b)*Y).det ≠ 0 ∧
    (∃ (l : ℕ) (F : Matrix (Fin l × (J × O)) (Fin (l+1) × (Q × I)) ℤ),
      (chain (system V a) (system V b) l * F).det ≠ 0) ∧
    ∀ p ∈ exceptions (system V b) Y, ∃ u : J → Q → I → ℤ, good p (system V u)

def AtCeiling (d : ℕ) (c : Bool) (N : ℕ) : Prop :=
  Certificate (words (block d c) N) (Fin (ceiling d c N)) (Fin N → Index d)

end IntegralSlices.Pencil

namespace IntegralSlices

/-- Two mutually inverse integer matrices realize every symmetric zero-corner slice by
congruence from a row-centered integral test in the rational polarization. -/
theorem centeredExtraction {I : Type} [Fintype I] [DecidableEq I] (o : I) :
    ∃ U W : Matrix I I ℤ, W * U = 1 ∧ U * W = 1 ∧
      ∀ F : Matrix I I ℤ, Fᵀ = F → F o o = 0 →
        ∃ M : Matrix I I ℤ, (∀ i, PLDR.Integral.row M i = 0) ∧
          ∀ i j, (((M i j : ℚ) - (PLDR.Integral.row M i : ℚ) / Fintype.card I) +
            ((M j i : ℚ) - (PLDR.Integral.row M j : ℚ) / Fintype.card I)) / 2 = (U * F * Uᵀ) i j := by
  sorry

/-- One integer right inverse works by tensor powers over every commutative ring. The statement
concerns the extracted presentation. -/
theorem everyPower (d : ℕ) (c : Bool) :
    ∃ R : Matrix (Bool × Slot d c) (Cell d) ℤ, ∀ (N : ℕ) (A : Type) [CommRing A],
      (tensor (table d c) N).map (Int.castRingHom A) *
        (tensor R N).map (Int.castRingHom A) = 1 := by
  sorry

/-- Any integer right inverse with one copy of the slice coordinates per label obeys the
dimension bound, even with unrestricted columns. -/
theorem capacity (d N : ℕ) (c : Bool) {J : Type} [Fintype J]
    (X : Matrix (Fin N → Cell d) (J × (Fin N → Slot d c)) ℤ)
    (Y : Matrix (J × (Fin N → Slot d c)) (Fin N → Cell d) ℤ) (h : X * Y = 1) :
    ((d+2)^2)^N ≤ Fintype.card J * ((d+2)*(d+3)/2 - (if c then 1 else 0))^N := by
  sorry

/-- Whenever one fewer than two to the N labels has insufficient capacity, the Boolean-word
construction has minimum label count. -/
theorem optimalWhenRounded (d N : ℕ) (c : Bool)
    (h : (2^N - 1) * ((d+2)*(d+3)/2 - (if c then 1 else 0))^N < ((d+2)^2)^N) :
    (∃ R : Matrix (Fin N → Bool × Slot d c) (Fin N → Cell d) ℤ, tensor (table d c) N * R = 1) ∧
    ∀ (J : Type) [Fintype J]
      (X : Matrix (Fin N → Cell d) (J × (Fin N → Slot d c)) ℤ)
      (Y : Matrix (J × (Fin N → Slot d c)) (Fin N → Cell d) ℤ),
      X * Y = 1 → 2^N ≤ Fintype.card J := by
  sorry

/-- The rounding hypothesis holds at feature width 64 through the fourth power, with either
choice of slots. -/
theorem fourCopies (N : ℕ) (hn : N ≤ 4) (c : Bool) :
    (2^N - 1) * (64*65/2 - (if c then 1 else 0))^N < (64^2)^N := by
  sorry

/-- The lower bound allows arbitrary token mixing and arbitrary integer input maps. -/
theorem allSitesBound (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (h : SiteRecovery T d c N m) :
    ceiling d c N ≤ m := by
  sorry

/-- One label above the output cut suffices at every power for both polarizations. After extraction the same integral coefficients work in every commutative ring. -/
theorem uniformOneExtra (T : Type) [Fintype T] [DecidableEq T]
    (d N : ℕ) (c : Bool) (hd : 1 ≤ d) :
    SiteRecovery T d c N (ceiling d c N + 1) ∧
    IntegralRecovery d c N (ceiling d c N + 1) := by
  sorry

/-- For every odd width at least three, the integer threshold for the ordinary form equals the ceiling at every power. -/
theorem ordinaryOddAllPowers (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d k N m : ℕ) (hw : d+2 = 2*k+1) :
    (SiteRecovery T d false N m ↔ ceiling d false N ≤ m) ∧
    (IntegralRecovery d false N m ↔ ceiling d false N ≤ m) := by
  sorry

/-- The explicit integer recurrence gives a sufficient arithmetic test for sharpness on the rational tensor and on its integral presentation. -/
theorem exactByGrowth (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : fits d N c) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

/-- Both forms attain the sharp threshold at every positive power through 79 at width 64. -/
theorem exactWidth64 (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (c : Bool) (hn : 1 ≤ N) (hk : N ≤ 79) :
    (SiteRecovery T 62 c N m ↔ ceiling 62 c N ≤ m) ∧
    (IntegralRecovery 62 c N m ↔ ceiling 62 c N ≤ m) := by
  sorry

/-- For a fixed family of integer left matrices, testing every prime suffices for integral recovery. The same family must work at all primes. -/
theorem primeCriterion (T : Type) [Fintype T] [DecidableEq T]
    (d N m : ℕ) (c : Bool) :
    (PrimeCover d c N m ↔ IntegralRecovery d c N m) ∧
    (PrimeCover d c N m → SiteRecovery T d c N m) := by
  sorry

/-- A second arithmetic test reuses kernel elements to gain a row in the next tensor factor. -/
theorem exactThreeCarry (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (h : 2 ≤ ceiling 1 true N)
    (r : 3^N ≤ (Three.advance^[N] (ceiling 1 true N,false)).1) :
    (SiteRecovery T 1 true N m ↔ ceiling 1 true N ≤ m) ∧
    (IntegralRecovery 1 true N m ↔ ceiling 1 true N ≤ m) := by
  sorry

/-- The centered form has the sharp threshold through power eleven at width three, including six labels at power three and nineteen at power five. -/
theorem exactThreeCentered (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (hn : 1 ≤ N) (hk : N ≤ 11) :
    (SiteRecovery T 1 true N m ↔ ceiling 1 true N ≤ m) ∧
    (IntegralRecovery 1 true N m ↔ ceiling 1 true N ≤ m) := by
  sorry

/-- The ordinary form has the sharp threshold through power 41 at width six. The square uses three labels. -/
theorem exactSixOrdinary (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (hn : 1 ≤ N) (hk : N ≤ 41) :
    (SiteRecovery T 4 false N m ↔ ceiling 4 false N ≤ m) ∧
    (IntegralRecovery 4 false N m ↔ ceiling 4 false N ≤ m) := by
  sorry

/-- The minimum at centered width four is six labels at power three and eighteen at power five. -/
theorem exactFourCentered (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (hn : N = 3 ∨ N = 5) :
    (SiteRecovery T 2 true N m ↔ ceiling 2 true N ≤ m) ∧
    (IntegralRecovery 2 true N m ↔ ceiling 2 true N ≤ m) := by
  sorry

/-- The first and second powers attain the dimension bound at every width for both forms. -/
theorem firstTwoPowers (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : N ≤ 2) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

/-- The third power attains the dimension bound at every width for both forms. -/
theorem cubeThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d m : ℕ) (c : Bool) (hd : 1 ≤ d) :
    (SiteRecovery T d c 3 m ↔ ceiling d c 3 ≤ m) ∧
    (IntegralRecovery d c 3 m ↔ ceiling d c 3 ≤ m) := by
  sorry

/-- The repeated pair is optimal whenever the width is at least N times two to the power N. -/
theorem wideThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (h : N*2^N ≤ d+2) :
    ceiling d c N = 2^N ∧
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

/-- At centered widths from four onward, carrying one row across adjacent factors yields another sufficient arithmetic test for exactness. -/
theorem exactByTransfer (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (h : transferFits d N) :
    (SiteRecovery T d true N m ↔ ceiling d true N ≤ m) ∧
    (IntegralRecovery d true N m ↔ ceiling d true N ≤ m) := by
  sorry

/-- The site problem and the extracted ring problem have the same exact threshold throughout the stated arithmetic range. -/
theorem exactThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : exactRange d c N) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

/-- One nonzero compressed determinant reduces the integral right inverse test for that family to its finitely many prime divisors. -/
theorem finitePrimeTest (d N m : ℕ) (c : Bool) :
    (∃ A : Fin m → (Fin N → Index d) → (Fin N → Index d) → ℤ,
      minorTest (system (words (block d c) N) A)) ↔ IntegralRecovery d c N m := by
  sorry

/-- An integer matrix pencil with a full row rank convolution and separate local solutions at the specified primes suffices to attain the ceiling. -/
theorem pencilThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (h : Pencil.AtCeiling d c N) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

namespace RestrictedImage
open Finset Module
def psi (t x : ℝ) := (1-t)*x+t*x^2
-- Keep the two source modules’ distinct instance witnesses. Otherwise Lean
-- shares this proof across sections and changes the exported definition.
set_option linter.auxLemma false in
@[local instance high] lemma weight._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def weight (c : Bool) (w : ℝ) :=
  (w*(w-2*(if c then 1 else 0))) / (w*(w+1)-2*(if c then 1 else 0))

abbrev Word (d n : ℕ) := Fin n → Index d
abbrev Array2 (K : Type) (d n : ℕ) := Word d n → Word d n → K
variable {d n : ℕ} {K : Type} [Field K]

/-- The tensor basis consists of indicators of boxes. Each coordinate is
an unordered pair and the centered form excludes (0,0). -/
def inSlice (c : Bool) (F : Array2 K d n) : Prop :=
  (∀ x y x' y', (∀ i, s(x i,y i) = s(x' i,y' i)) → F x y = F x' y') ∧
  (c = true → ∀ x y, (∃ i, (x i).val = 0 ∧ (y i).val = 0) → F x y = 0)

abbrev Box (d : ℕ) (c : Bool) (n : ℕ) := Fin n → Slot d c

/-- The scalar extension of the integer box indicators. -/
def expand (d : ℕ) (c : Bool) (n : ℕ) : (Box d c n → K) →ₗ[K] Array2 K d n where
  toFun a x y := ∑ b, (words (block d c) n b x y : K) * a b
  map_add' a b := by funext x y; simp [mul_add,sum_add_distrib]
  map_smul' a v := by funext x y; simp [mul_sum,mul_left_comm]

variable {q : ℕ}

def push (c : Bool) (Z : (Word d n → K) →ₗ[K] (Fin q → K)) :
    (Box d c n → K) →ₗ[K] (Word d n → Fin q → K) where
  toFun a y := Z (fun x => expand d c n a x y)
  map_add' a b := by
    funext y
    simp only [map_add,Pi.add_apply]
    exact Z.map_add (fun x => expand d c n a x y) (fun x => expand d c n b x y)
  map_smul' a b := by
    funext y
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    exact Z.map_smul a (fun x => expand d c n b x y)

end RestrictedImage

open RestrictedImage Module

/-- Over any field, a common column subspace bounds the dimension of an arbitrary family of box slices at every tensor power. -/
theorem restrictedImage {K : Type} [Field K] {d : ℕ} (hd : 1 ≤ d) (c : Bool) (n : ℕ)
    (S : Submodule K (Array2 K d n)) (W : Submodule K (Word d n → K))
    (hs : ∀ F ∈ S, inSlice c F) (hw : ∀ F ∈ S, ∀ y, (fun x => F x y) ∈ W) :
    (finrank K S : ℝ) ≤ (count d c : ℝ)^n * psi (weight c (d+2:ℕ))
      ((finrank K W:ℝ) / ((d+2 : ℕ):ℝ)^n) := by
  sorry

/-- Under both rectangular inequalities, the rank of the box map after a linear test gives the required codimension bound for all labels. -/
theorem uniformLocalRank {K : Type} [Field K] {d n q : ℕ} {l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (Z : (Word d n → K) →ₗ[K] (Fin q → K))
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    let z := finrank K (LinearMap.range Z)
    z*(q+((d+2)^n-z))+4*z ≤ l*finrank K (LinearMap.range (push c Z)) := by
  sorry

namespace Rectangular
variable {K : Type} [Field K] {d n q l : ℕ}
def onto (c : Bool) (A : Fin l → Fin q → Word d n → K) : Prop :=
  ∀ T : Fin q → Word d n → K, ∃ b : Fin l → Box d c n → K, ∀ j x,
    ∑ i, ∑ y, A i j y * expand d c n (b i) y x = T j x
end Rectangular

/-- Over every finite field the proportion of non-surjective systems is at most 4/(p^4-1) under the two rectangular hypotheses. A surjective system exists. -/
theorem finiteFieldRectangle (K : Type) [Field K] [Fintype K] {d n q l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    Nat.card {A : Fin l → Fin q → Word d n → K // ¬Rectangular.onto c A} *
      (Fintype.card K ^ 4-1) ≤ 4 * Nat.card (Fin l → Fin q → Word d n → K) ∧
    ∃ A : Fin l → Fin q → Word d n → K, Rectangular.onto c A := by
  sorry

/-- One integral tuple has full rational rank and works simultaneously at any prescribed finite set of primes under the rectangular hypotheses. -/
theorem finitePrimeRectangle {d n q l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ))
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∃ (A : Fin l → Fin q → Word d n → ℤ) (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ),
      (system (words (block d c) n) A * Y).det ≠ 0 ∧
      ∀ p ∈ S, Pencil.good p (system (words (block d c) n) A) := by
  sorry

namespace Incidence
def blockFit (d : ℕ) (c : Bool) (i j k : ℕ) : Prop :=
  let w := d+2
  let a := w * (w - 2*(if c then 1 else 0))
  let r := count d c
  (k+4)*w^i ≤ ceiling d c (i+j)*r^i ∧ w^i*(2*r) ≤ k*a ∧
    (w^(i+j)+4)*w^j ≤ k*r^j ∧ w^j*(2*r) ≤ w^(i+j)*a

def blockRange (d : ℕ) (c : Bool) (N : ℕ) : Prop :=
  ∃ i j k, N = i+j ∧ blockFit d c i j k

end Incidence

/-- Under the two rectangular inequalities, a single integral tuple has a right inverse over the integers. Its reduction works at every prime. -/
theorem integralRectangle {d n q l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    ∃ (A : Fin l → Fin q → Word d n → ℤ) (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ),
      system (words (block d c) n) A * Y = 1 := by
  sorry

/-- Every split satisfying the two integral rectangular tests attains the exact threshold, including both the original site maps and the extracted identity over commutative rings. -/
theorem blockThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : Incidence.blockRange d c N) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

/-- Both forms attain the threshold at every width through power 11 and at widths 3 through 64 through power 256, except centered width 4 at power 4. -/
theorem windowThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d)
    (hw : (d+2 ≤ 64 ∧ N ≤ 256) ∨ N ≤ 11) (he : ¬ (d=2 ∧ c=true ∧ N=4)) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

/-- The sharp integer threshold for both forms at every width and power outside
the single centered fourth power at width four. -/
theorem exactExceptFourth (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (he : ¬ (d=2 ∧ c=true ∧ N=4)) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

/-- The full conjunction in the integer problem is equivalent to just one
ten-label decision in the extracted presentation. -/
theorem allPowersIffFourth :
    (∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ (c : Bool) (m : ℕ)
      (T : Type) [Fintype T] [DecidableEq T] [Nonempty T],
      (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
      (IntegralRecovery d c N m ↔ ceiling d c N ≤ m)) ↔ IntegralRecovery 2 true 4 10 := by
  sorry

/-- A ten-label integer right inverse at the centered fourth power of width four. -/
theorem centeredFourTen : IntegralRecovery 2 true 4 10 := by
  sorry

/-- Theorem C.1 for both forms, all widths at least three and all positive powers.
The original site matrices may mix tokens. The extracted construction works over
every commutative ring. -/
theorem integerAllPowers :
    ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ (c : Bool) (m : ℕ)
      (T : Type) [Fintype T] [DecidableEq T] [Nonempty T],
      (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
      (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  sorry

end IntegralSlices

end

noncomputable section
open Matrix Finset Filter Topology

namespace PLGADistortion
open IntegralSlices

section
variable {I J : Type} [Fintype I] [Fintype J]

/-- Squared Frobenius norm, summed over all entries. -/
def mass (A : Matrix I J ℝ) := ∑ j, ∑ i, (A i j)^2

/-- Read integer coefficients as real numbers. -/
def castZ (M : Matrix I J ℤ) := M.map (Int.castRingHom ℝ)

end
/-- Feature words of length N. -/
abbrev W (d N : ℕ) := Fin N → Index d
/-- Output words of ordered matrix entries. -/
abbrev O (d N : ℕ) := Fin N → Cell d
/-- Flattened coefficients including both ordered tokens and ordered feature inputs. -/
abbrev Out (T I : Type) (R : Type) := Matrix ((T × I) × (T × I)) (I × I) R
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq T] [Nonempty T]
  {d N m a b : ℕ} {c ints noG : Bool}

/-- Require an integral site matrix when the flag is true. -/
def allowed (ints : Bool) (A : Matrix I J ℝ) : Prop :=
  ints = true → ∃ M : Matrix I J ℤ, A = castZ M

/-- Real coefficient matrix of the powered polarization with token contraction. -/
def source (T : Type) [DecidableEq T] (d N : ℕ) (c : Bool) :=
  token T ((powerMat (polar d c) N).map (Rat.castHom ℝ))

/-- Exact image under m first-input and output maps and one common second-input map. -/
def imageOf (d N m : ℕ) (c ints : Bool) (Z : Out T (W d N) ℝ) : Prop :=
  ∃ (A : Fin m → Matrix (T × W d N) (T × W d N) ℝ)
    (B : Matrix (T × W d N) (T × W d N) ℝ)
    (L : Fin m → Matrix (O d N) (W d N × W d N) ℝ),
    (∀ j, allowed ints (A j)) ∧ allowed ints B ∧ (∀ j, allowed ints (L j)) ∧
    Z = ∑ j, kronecker (A j) B * source T d N c * L j

/-- Coefficient block for a fixed ordered pair of tokens. -/
def slice {R : Type} (X : Out T I R) (t u : T) :=
  X.submatrix (fun p : I × I => ((t,p.1),(u,p.2))) id

/-- Total squared Frobenius error across every token block. -/
def errorMass (E : Out T I ℝ) := ∑ t, ∑ u, mass (slice E t u)

/-- Squared Frobenius norm of the token-contracted identity target. -/
def normSq (T I : Type) [Fintype T] [Fintype I] : ℝ :=
  Fintype.card T * (Fintype.card (I × I) : ℝ)

/-- Attainable relative squared errors on the dyadic grid. The two flags impose integral maps and vanishing divisible error. -/
def lossSet (T : Type) [DecidableEq T] [Fintype T] (d N m a b : ℕ) (c ints noG : Bool) : Set ℝ :=
  {x | ∃ (Z H : Out T (W d N) ℤ) (D E : Out T (W d N) ℝ),
    imageOf d N m c ints D ∧ castZ Z = (2:ℝ)^b • D ∧
    (noG = true → H = 0) ∧
    token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℝ) =
      D + (2:ℝ)^a • castZ H + E ∧
    x = errorMass E / normSq T (W d N)}

/-- Infimum of the admissible relative squared errors. -/
def distortion (T : Type) [DecidableEq T] [Fintype T] (d N m a b : ℕ) (c ints noG : Bool) :=
  sInf (lossSet T d N m a b c ints noG)

/-- Fraction of the full feature-pair dimension retained by the symmetric image. -/
def density (d : ℕ) (c : Bool) : ℝ := count d c / (((d:ℝ)+2)^2)

/-- Nonnegative part of the fraction of dimension left uncovered at budget m. -/
def ideal (d N m : ℕ) (c : Bool) : ℝ := max 0 (1-(m:ℝ)*density d c ^ N)

theorem finite_bounds (hd : 1 ≤ d) (ha : 0 < a) :
    let D := distortion T d N m a b c ints noG
    max 0 (1-(m:ℝ)*density d c ^ N - 2*b/a) ≤ D ∧
    D ≤ ideal d N m c + density d c ^ N := by
  sorry

theorem uniform (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    [∀ n, Nonempty (T n)] (hd : 1 ≤ d) (c ints noG : Bool) (m a b : ℕ → ℕ)
    (ha : ∀ N, 0 < a N) (hb : Tendsto (fun N => (b N:ℝ)/a N) atTop (𝓝 0)) :
    Tendsto (fun N => distortion (T N) d N (m N) (a N) (b N) c ints noG -
      ideal d N (m N) c) atTop (𝓝 0) := by
  sorry

theorem half (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    [∀ n, Nonempty (T n)] (hd : 1 ≤ d) (c ints noG : Bool) (m a b : ℕ → ℕ)
    (ha : ∀ N, 0 < a N) (hb : Tendsto (fun N => (b N:ℝ)/a N) atTop (𝓝 0))
    (hm : Tendsto (fun N => (m N:ℝ)*density d c ^ N) atTop (𝓝 (1/2))) :
    Tendsto (fun N => distortion (T N) d N (m N) (a N) (b N) c ints noG) atTop (𝓝 (1/2)) := by
  sorry

/-- A fixed dyadic grid forces positive loss below the exact dimension threshold. -/
theorem grid_lower (hd : 1 ≤ d) (ha : 0 < a) :
    ideal d N m c / (2:ℝ)^(2*b) ≤ distortion T d N m a b c ints noG := by
  sorry

/-- For positive power and divisibility exponent the minimum is zero exactly at or above the ceiling. -/
theorem zero_loss_iff (hd : 1 ≤ d) (hn : 1 ≤ N) (ha : 0 < a) :
    distortion T d N m a b c ints noG = 0 ↔ ceiling d c N ≤ m := by
  sorry

/-- The infimum on each fixed grid is a feasible loss, including at power zero. -/
theorem distortion_mem_lossSet (hd : 1 ≤ d) :
    distortion T d N m a b c ints noG ∈ lossSet T d N m a b c ints noG := by
  sorry

end PLGADistortion

noncomputable section
namespace IntegralSlices
open Matrix Finset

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
  sorry

end IntegralSlices
