module

public import SliceCore.Square.FiniteRemainder
public import SliceCore.Pencil
public import SliceCore.FiniteTest
public import SliceCore.Specific
public import SliceCore.Fourth.Proof

@[expose] public section
noncomputable section
open Matrix

namespace IntegralSlices

/-- Two mutually inverse integer matrices realize every symmetric zero-corner slice by
congruence from a row-centered integral test in the rational polarization. -/
theorem centeredExtraction {I : Type} [Fintype I] [DecidableEq I] (o : I) :
    ∃ U W : Matrix I I ℤ, W * U = 1 ∧ U * W = 1 ∧
      ∀ F : Matrix I I ℤ, Fᵀ = F → F o o = 0 →
        ∃ M : Matrix I I ℤ, (∀ i, PLDR.Integral.row M i = 0) ∧
          ∀ i j, (((M i j : ℚ) - (PLDR.Integral.row M i : ℚ) / Fintype.card I) +
            ((M j i : ℚ) - (PLDR.Integral.row M j : ℚ) / Fintype.card I)) / 2 = (U * F * Uᵀ) i j := by
  exact extract o

/-- One integer right inverse works by tensor powers over every commutative ring. The statement
concerns the extracted presentation. -/
theorem everyPower (d : ℕ) (c : Bool) :
    ∃ R : Matrix (Bool × Slot d c) (Cell d) ℤ, ∀ (N : ℕ) (A : Type) [CommRing A],
      (tensor (table d c) N).map (Int.castRingHom A) *
        (tensor R N).map (Int.castRingHom A) = 1 := by
  exact universal d c

/-- Any integer right inverse with one copy of the slice coordinates per label obeys the
dimension bound, even with unrestricted columns. -/
theorem capacity (d N : ℕ) (c : Bool) {J : Type} [Fintype J]
    (X : Matrix (Fin N → Cell d) (J × (Fin N → Slot d c)) ℤ)
    (Y : Matrix (J × (Fin N → Slot d c)) (Fin N → Cell d) ℤ) (h : X * Y = 1) :
    ((d+2)^2)^N ≤ Fintype.card J * ((d+2)*(d+3)/2 - (if c then 1 else 0))^N := by
  exact lower d N c X Y h

/-- Whenever one fewer than two to the N labels has insufficient capacity, the Boolean-word
construction has minimum label count. -/
theorem optimalWhenRounded (d N : ℕ) (c : Bool)
    (h : (2^N - 1) * ((d+2)*(d+3)/2 - (if c then 1 else 0))^N < ((d+2)^2)^N) :
    (∃ R : Matrix (Fin N → Bool × Slot d c) (Fin N → Cell d) ℤ, tensor (table d c) N * R = 1) ∧
    ∀ (J : Type) [Fintype J]
      (X : Matrix (Fin N → Cell d) (J × (Fin N → Slot d c)) ℤ)
      (Y : Matrix (J × (Fin N → Slot d c)) (Fin N → Cell d) ℤ),
      X * Y = 1 → 2^N ≤ Fintype.card J := by
  exact sharp d N c h

/-- The rounding hypothesis holds at feature width 64 through the fourth power, with either
choice of slots. -/
theorem fourCopies (N : ℕ) (hn : N ≤ 4) (c : Bool) :
    (2^N - 1) * (64*65/2 - (if c then 1 else 0))^N < (64^2)^N := by
  exact width64 N hn c

/-- The lower bound allows arbitrary token mixing and arbitrary integer input maps. -/
theorem allSitesBound (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (h : SiteRecovery T d c N m) :
    ceiling d c N ≤ m := by
  exact site_lower h

/-- One label above the output cut suffices at every power for both polarizations. After extraction the same integral coefficients work in every commutative ring. -/
theorem uniformOneExtra (T : Type) [Fintype T] [DecidableEq T]
    (d N : ℕ) (c : Bool) (hd : 1 ≤ d) :
    SiteRecovery T d c N (ceiling d c N + 1) ∧
    IntegralRecovery d c N (ceiling d c N + 1) := by
  have h := within_one hd c N
  exact ⟨h.sites T,h.rings⟩

/-- For every odd width at least three, the integer threshold for the ordinary form equals the ceiling at every power. -/
theorem ordinaryOddAllPowers (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d k N m : ℕ) (hw : d+2 = 2*k+1) :
    (SiteRecovery T d false N m ↔ ceiling d false N ≤ m) ∧
    (IntegralRecovery d false N m ↔ ceiling d false N ≤ m) := by
  exact ⟨⟨site_lower,fun h => ((odd_exact d k N m hw).mpr h).sites T⟩,
    rings_iff.trans (odd_exact d k N m hw)⟩

/-- The explicit integer recurrence gives a sufficient arithmetic test for sharpness on the rational tensor and on its integral presentation. -/
theorem exactByGrowth (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : fits d N c) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact ⟨⟨site_lower,fun e => ((exact_of_fits hd h).mpr e).sites T⟩,
    rings_iff.trans (exact_of_fits hd h)⟩

/-- Both forms attain the sharp threshold at every positive power through 79 at width 64. -/
theorem exactWidth64 (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (c : Bool) (hn : 1 ≤ N) (hk : N ≤ 79) :
    (SiteRecovery T 62 c N m ↔ ceiling 62 c N ≤ m) ∧
    (IntegralRecovery 62 c N m ↔ ceiling 62 c N ≤ m) := by
  exact exactByGrowth T 62 N m c (by decide) (fits64 N c hn hk)

/-- For a fixed family of integer left matrices, testing every prime suffices for integral recovery. The same family must work at all primes. -/
theorem primeCriterion (T : Type) [Fintype T] [DecidableEq T]
    (d N m : ℕ) (c : Bool) :
    (PrimeCover d c N m ↔ IntegralRecovery d c N m) ∧
    (PrimeCover d c N m → SiteRecovery T d c N m) := by
  exact ⟨prime_iff.trans rings_iff.symm,fun h => (prime_iff.mp h).sites T⟩

/-- A second arithmetic test reuses kernel elements to gain a row in the next tensor factor. -/
theorem exactThreeCarry (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (h : 2 ≤ ceiling 1 true N)
    (r : 3^N ≤ (Three.advance^[N] (ceiling 1 true N,false)).1) :
    (SiteRecovery T 1 true N m ↔ ceiling 1 true N ≤ m) ∧
    (IntegralRecovery 1 true N m ↔ ceiling 1 true N ≤ m) := by
  exact (Three.output h r).threshold T m

/-- The centered form has the sharp threshold through power eleven at width three, including six labels at power three and nineteen at power five. -/
theorem exactThreeCentered (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (hn : 1 ≤ N) (hk : N ≤ 11) :
    (SiteRecovery T 1 true N m ↔ ceiling 1 true N ≤ m) ∧
    (IntegralRecovery 1 true N m ↔ ceiling 1 true N ≤ m) := by
  exact (centered_small N hn hk).threshold T m

/-- The ordinary form has the sharp threshold through power 41 at width six. The square uses three labels. -/
theorem exactSixOrdinary (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (hn : 1 ≤ N) (hk : N ≤ 41) :
    (SiteRecovery T 4 false N m ↔ ceiling 4 false N ≤ m) ∧
    (IntegralRecovery 4 false N m ↔ ceiling 4 false N ≤ m) := by
  exact (ordinary_six N hn hk).threshold T m

/-- The minimum at centered width four is six labels at power three and eighteen at power five. -/
theorem exactFourCentered (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (N m : ℕ) (hn : N = 3 ∨ N = 5) :
    (SiteRecovery T 2 true N m ↔ ceiling 2 true N ≤ m) ∧
    (IntegralRecovery 2 true N m ↔ ceiling 2 true N ≤ m) := by
  exact (centered_four N hn).threshold T m

/-- The first and second powers attain the dimension bound at every width for both forms. -/
theorem firstTwoPowers (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : N ≤ 2) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact (first_two hd h c).threshold T m

/-- The third power attains the dimension bound at every width for both forms. -/
theorem cubeThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d m : ℕ) (c : Bool) (hd : 1 ≤ d) :
    (SiteRecovery T d c 3 m ↔ ceiling d c 3 ≤ m) ∧
    (IntegralRecovery d c 3 m ↔ ceiling d c 3 ≤ m) := by
  exact (cube_exact hd c).threshold T m

/-- The repeated pair is optimal whenever the width is at least N times two to the power N. -/
theorem wideThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (h : N*2^N ≤ d+2) :
    ceiling d c N = 2^N ∧
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact ⟨wide d N c h,(wide_exact c h).threshold T m⟩

/-- At centered widths from four onward, carrying one row across adjacent factors yields another sufficient arithmetic test for exactness. -/
theorem exactByTransfer (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (h : transferFits d N) :
    (SiteRecovery T d true N m ↔ ceiling d true N ≤ m) ∧
    (IntegralRecovery d true N m ↔ ceiling d true N ≤ m) := by
  exact (transfer_exact h).threshold T m

/-- The site problem and the extracted ring problem have the same exact threshold throughout the stated arithmetic range. -/
theorem exactThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : exactRange d c N) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact (covered_exact hd h).threshold T m

/-- One nonzero compressed determinant reduces the integral right inverse test for that family to its finitely many prime divisors. -/
theorem finitePrimeTest (d N m : ℕ) (c : Bool) :
    (∃ A : Fin m → (Fin N → Index d) → (Fin N → Index d) → ℤ,
      minorTest (system (words (block d c) N) A)) ↔ IntegralRecovery d c N m := by
  exact test_iff d N m c

/-- An integer matrix pencil with a full row rank convolution and separate local solutions at the specified primes suffices to attain the ceiling. -/
theorem pencilThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (h : Pencil.AtCeiling d c N) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact Pencil.threshold h T

open RestrictedImage Module

/-- Over any field, a common column subspace bounds the dimension of an arbitrary family of box slices at every tensor power. -/
theorem restrictedImage {K : Type} [Field K] {d : ℕ} (hd : 1 ≤ d) (c : Bool) (n : ℕ)
    (S : Submodule K (Array2 K d n)) (W : Submodule K (Word d n → K))
    (hs : ∀ F ∈ S, inSlice c F) (hw : ∀ F ∈ S, ∀ y, (fun x => F x y) ∈ W) :
    (finrank K S : ℝ) ≤ (count d c : ℝ)^n * psi (weight c (d+2:ℕ))
      ((finrank K W:ℝ) / ((d+2 : ℕ):ℝ)^n) := by
  exact restricted hd c n S W hs hw

/-- Under both rectangular inequalities, the rank of the box map after a linear test gives the required codimension bound for all labels. -/
theorem uniformLocalRank {K : Type} [Field K] {d n q : ℕ} {l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (Z : (Word d n → K) →ₗ[K] (Fin q → K))
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    let z := finrank K (LinearMap.range Z)
    z*(q+((d+2)^n-z))+4*z ≤ l*finrank K (LinearMap.range (push c Z)) := by
  exact local_rank hd c Z capacity threshold

/-- Over every finite field the proportion of non-surjective systems is at most 4/(p^4-1) under the two rectangular hypotheses. A surjective system exists. -/
theorem finiteFieldRectangle (K : Type) [Field K] [Fintype K] {d n q l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    Nat.card {A : Fin l → Fin q → Word d n → K // ¬Rectangular.onto c A} *
      (Fintype.card K ^ 4-1) ≤ 4 * Nat.card (Fin l → Fin q → Word d n → K) ∧
    ∃ A : Fin l → Fin q → Word d n → K, Rectangular.onto c A := by
  exact Rectangular.rectangular hd c capacity threshold

/-- One integral tuple has full rational rank and works simultaneously at any prescribed finite set of primes under the rectangular hypotheses. -/
theorem finitePrimeRectangle {d n q l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ))
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∃ (A : Fin l → Fin q → Word d n → ℤ) (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ),
      (system (words (block d c) n) A * Y).det ≠ 0 ∧
      ∀ p ∈ S, Pencil.good p (system (words (block d c) n) A) := by
  exact Rectangular.simultaneous hd c capacity threshold S hs

/-- Under the two rectangular inequalities, a single integral tuple has a right inverse over the integers. Its reduction works at every prime. -/
theorem integralRectangle {d n q l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    ∃ (A : Fin l → Fin q → Word d n → ℤ) (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ),
      system (words (block d c) n) A * Y = 1 := by
  obtain ⟨A,hA⟩ := (covers_iff _).mp (Incidence.rectangular_integer hd c capacity threshold)
  exact ⟨A,Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA⟩

/-- Every split satisfying the two integral rectangular tests attains the exact threshold, including both the original site maps and the extracted identity over commutative rings. -/
theorem blockThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (h : Incidence.blockRange d c N) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact (Incidence.of_blocks hd h).threshold T m

/-- Both forms attain the threshold at every width through power 11 and at widths 3 through 64 through power 256, except centered width 4 at power 4. -/
theorem windowThreshold (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d)
    (hw : (d+2 ≤ 64 ∧ N ≤ 256) ∨ N ≤ 11) (he : ¬ (d=2 ∧ c=true ∧ N=4)) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact (Incidence.in_window hd hw he).threshold T m

/-- The sharp integer threshold for both forms at every width and power outside
the single centered fourth power at width four. -/
theorem exactExceptFourth (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) (hd : 1 ≤ d) (he : ¬ (d=2 ∧ c=true ∧ N=4)) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact Bounds.threshold_except_four hd he m T

/-- The full conjunction in the integer problem is equivalent to just one
ten-label decision in the extracted presentation. -/
theorem allPowersIffFourth :
    (∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ (c : Bool) (m : ℕ)
      (T : Type) [Fintype T] [DecidableEq T] [Nonempty T],
      (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
      (IntegralRecovery d c N m ↔ ceiling d c N ≤ m)) ↔ IntegralRecovery 2 true 4 10 := by
  exact Bounds.full_iff_four.trans rings_iff.symm

/-- A ten-label integer right inverse at the centered fourth power of width four. -/
theorem centeredFourTen : IntegralRecovery 2 true 4 10 := by
  exact rings_iff.mpr Circuit.integer_four

/-- Theorem C.1 for both forms, all widths at least three and all positive powers.
The original site matrices may mix tokens. The extracted construction works over
every commutative ring. -/
theorem integerAllPowers :
    ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ (c : Bool) (m : ℕ)
      (T : Type) [Fintype T] [DecidableEq T] [Nonempty T],
      (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
      (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  exact allPowersIffFourth.mpr centeredFourTen

end IntegralSlices
