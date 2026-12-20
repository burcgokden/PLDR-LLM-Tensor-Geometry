module
public import SliceCore.IntegralSolution
/-!
# Exact label counts along a rational interpolation

This file imports SliceCore.IntegralSolution. The notation follows its
width convention. The external width D is d + 2. The Boolean c selects row
centering, and k gives the interpolation parameter 1 / (1 + k).

The proofs of feature and output_bound adapt Realizes.sites and cut from
this repository's Apache-2.0 licensed integer development. This file
extends that work with a modular determinant argument for interpolated sources.
The general theorem is exact_blend. The width-64 example is tenth.
-/
@[expose] public section
noncomputable section
open Matrix Finset IntegralSlices
namespace PLGAInterpolation
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype O]
variable {d N m : ℕ} {c : Bool}
/-- The coefficient of the reflected upper triangle is twice the symmetric one
above the diagonal, unchanged on it, and zero below it. -/
def weight (x : Cell d) : ℤ := if x.1 < x.2 then 2 else if x.1 = x.2 then 1 else 0

def triangular (d : ℕ) (c : Bool) : Matrix (Cell d) (Cell d) ℚ :=
  Matrix.of fun x o => (weight x : ℚ) * polar d c x o

/-- The interpolation parameter is 1/(1+k). Width is d+2, as in IntegralSlices. -/
def blend (d : ℕ) (c : Bool) (k : ℕ) : Matrix (Cell d) (Cell d) ℚ :=
  ((1 + (k : ℚ))⁻¹) • polar d c + (1 - (1 + (k : ℚ))⁻¹) • triangular d c

def half (c : Bool) (x y i j : Index d) : ℤ :=
  if x = i then (if y = j then (d:ℤ)+2 else 0) - (if c then 1 else 0) else 0

def cleared (d : ℕ) (c : Bool) (k : ℕ) : Matrix (Cell d) (Cell d) ℤ :=
  Matrix.of fun x o => (1 + k * weight x) *
    (half c x.1 x.2 o.1 o.2 + half c x.2 x.1 o.1 o.2)

def denom (d k : ℕ) : ℤ := 2 * ((d:ℤ)+2) * (1 + k)

lemma half_cast (c : Bool) (x y i j : Index d) :
    (half c x y i j : ℚ) = ((d:ℚ)+2) *
      (if x = i then (if y = j then 1 else 0) - (if c then 1/((d:ℚ)+2) else 0) else 0) := by
  have hd : (d : ℚ)+2 ≠ 0 := by positivity
  unfold half
  split_ifs <;> push_cast <;> field_simp <;> ring

lemma clear_coeff (d k : ℕ) (c : Bool) :
    asRat (cleared d c k) = (denom d k : ℚ) • blend d c k := by
  ext ⟨x,y⟩ ⟨i,j⟩
  have hd : (d : ℚ)+2 ≠ 0 := by positivity
  have hk : 1+(k : ℚ) ≠ 0 := by positivity
  simp only [cleared, denom, asRat, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.of_apply, blend, triangular, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    polar, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_ofNat,
    Nat.cast_add, Nat.cast_ofNat, half_cast]
  field_simp
  ring

def wordZ (X : Matrix (I × I) O ℤ) (N : ℕ) :
    Matrix ((Fin N → I) × (Fin N → I)) (Fin N → O) ℤ :=
  Matrix.of fun z a => ∏ i, X (z.1 i,z.2 i) (a i)

lemma clear_words (d k N : ℕ) (c : Bool) :
    asRat (wordZ (cleared d c k) N) = (denom d k : ℚ)^N • powerMat (blend d c k) N := by
  ext ⟨x,y⟩ a
  have h (i : Fin N) := congrArg (fun M => M (x i,y i) (a i)) (clear_coeff d k c)
  simp only [asRat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [asRat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    wordZ, powerMat, Matrix.of_apply, map_prod, h, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma mod_words (d k N : ℕ) (c : Bool) (p : ℕ) (hk : p ∣ k) :
    (wordZ (cleared d c k) N).map (Int.castRingHom (ZMod p)) =
    (wordZ (cleared d c 0) N).map (Int.castRingHom (ZMod p)) := by
  ext ⟨x,y⟩ a
  simp [wordZ, cleared, (ZMod.natCast_eq_zero_iff k p).mpr hk]


/-- Compose integer site maps with the coefficient matrix and sum over labels. -/
def combine (A : J → Matrix I I ℤ) (B : Matrix I I ℤ)
    (L : J → Matrix O (I × I) ℤ) (X : Matrix (I × I) O ℤ) : Matrix (I × I) (I × I) ℤ :=
  ∑ j, kronecker (A j) B * X * L j

lemma combine_mod (A : J → Matrix I I ℤ) (B : Matrix I I ℤ)
    (L : J → Matrix O (I × I) ℤ) {X Y : Matrix (I × I) O ℤ}
    {p : ℕ} (h : X.map (Int.castRingHom (ZMod p)) = Y.map (Int.castRingHom (ZMod p))) :
    (Int.castRingHom (ZMod p)).mapMatrix (combine A B L X) =
    (Int.castRingHom (ZMod p)).mapMatrix (combine A B L Y) := by
  unfold combine
  rw [map_sum, map_sum]
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, h]

lemma combine_Q (A : J → Matrix I I ℤ) (B : Matrix I I ℤ)
    (L : J → Matrix O (I × I) ℤ) {X : Matrix (I × I) O ℤ}
    {V : Matrix (I × I) O ℚ} {a : ℚ} (h : asRat X = a • V) :
    asRat (combine A B L X) =
      a • ∑ j, kronecker (asRat (A j)) (asRat B) * V * asRat (L j) := by
  change (Int.castRingHom ℚ).mapMatrix (combine A B L X) = _
  unfold combine
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change asRat _ = _
  rw [rat_mul,rat_mul,rat_kronecker,h,Matrix.mul_smul,Matrix.smul_mul]

lemma transfer_det {p : ℕ} [Fact p.Prime] (X Y : Matrix I I ℤ) (a : ℤ)
    (hn : (a : ZMod p) ≠ 0) (hx : asRat X = (a : ℚ) • (1 : Matrix I I ℚ))
    (he : (Int.castRingHom (ZMod p)).mapMatrix X = (Int.castRingHom (ZMod p)).mapMatrix Y) :
    IsUnit (asRat Y).det := by
  have eq : X = a • (1 : Matrix I I ℤ) := by
    ext i j
    have h := congrArg (fun M => M i j) hx
    apply (Int.cast_inj (α := ℚ)).mp
    simpa [asRat, Matrix.one_apply] using h
  have hdet : (Int.castRingHom (ZMod p)) Y.det ≠ 0 := by
    rw [RingHom.map_det, ← he, ← RingHom.map_det, eq, Matrix.det_smul, Matrix.det_one, mul_one]
    rw [map_pow]
    exact pow_ne_zero _ hn
  have hnz : Y.det ≠ 0 := fun heq => hdet (by rw [heq,map_zero])
  apply isUnit_iff_ne_zero.mpr
  change ((Int.castRingHom ℚ).mapMatrix Y).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hnz

/-- Reuse the single-token integer identity before extending to a token alphabet. -/
lemma feature (h : IntegralRecovery d c N m) :
    let W := Fin N → Index d
    ∃ (A : Fin m → Matrix W W ℤ) (B : Matrix W W ℤ)
      (L : Fin m → Matrix (Fin N → Cell d) (W × W) ℤ),
      (∑ j, kronecker (asRat (A j)) (asRat B) * powerMat (polar d c) N * asRat (L j)) =
        (1 : Matrix (W × W) (W × W) ℚ) := by
  obtain ⟨A,L,e⟩ := h
  obtain ⟨W,M,hw⟩ := word_extract d N c
  refine ⟨fun j => A j * W, W, fun j => M * L j, ?_⟩
  let I := Fin N → Index d
  have h1 : (∑ j, kronecker (asRat (A j)) (1 : Matrix I I ℚ) *
      asRat (flat (words (block d c) N)) * asRat (L j)) = 1 := e ℚ
  rw [← h1, hw]
  apply Finset.sum_congr rfl
  intro j _
  rw [rat_mul,rat_mul]
  have hk : kronecker (asRat (A j) * asRat W) (asRat W) =
      kronecker (asRat (A j)) (1 : Matrix (Fin N → Index d) (Fin N → Index d) ℚ) *
        kronecker (asRat W) (asRat W) := by
    simpa only [kronecker, Matrix.one_mul] using
      Matrix.mul_kronecker_mul (asRat (A j)) (asRat W)
        (1 : Matrix (Fin N → Index d) (Fin N → Index d) ℚ) (asRat W)
  rw [hk]
  simp only [Matrix.mul_assoc]

lemma rational_upper (h : IntegralRecovery d c N m)
    {p k : ℕ} (hp : p.Prime) (hk : p ∣ k) (hd : ¬p ∣ 2*(d+2)) :
    let W := Fin N → Index d
    ∃ (A : Fin m → Matrix W W ℚ) (B : Matrix W W ℚ)
      (L : Fin m → Matrix (Fin N → Cell d) (W × W) ℚ),
      (∑ j, kronecker (A j) B * powerMat (blend d c k) N * L j) =
        (1 : Matrix (W × W) (W × W) ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,L,eq⟩ := feature h
  let V (b : ℕ) := combine A B L (wordZ (cleared d c b) N)
  have hbase : asRat (V 0) = ((denom d 0 ^ N : ℤ) : ℚ) • 1 := by
    unfold V
    rw [combine_Q A B L (clear_words d 0 N c)]
    have hz : blend d c 0 = polar d c := by simp [blend]
    rw [hz,eq,Int.cast_pow]
  have hn : (denom d 0 : ZMod p) ≠ 0 := by
    have hn' := mt (ZMod.natCast_eq_zero_iff (2*(d+2)) p).mp hd
    simpa [denom] using hn'
  have hpow : ((denom d 0 ^ N : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_pow]
    exact pow_ne_zero _ hn
  have hdet := transfer_det (V 0) (V k) _ hpow hbase
    (combine_mod A B L (mod_words d k N c p hk).symm)
  refine ⟨fun j => asRat (A j), asRat B,
    fun j => (denom d k : ℚ)^N • (asRat (L j) * (asRat (V k))⁻¹), ?_⟩
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [← Matrix.smul_mul, ← combine_Q A B L (clear_words d k N c)]
  exact Matrix.mul_nonsing_inv _ hdet

variable (K : Type) [Field K] [CharZero K] (T : Type) [Fintype T] [DecidableEq T]

/-- Arbitrary local maps, including mixing the token and feature indices.
Only the first map and the output map depend on the label. -/
def feasible (X : Matrix (Cell d) (Cell d) ℚ) (N m : ℕ) : Prop :=
  let W := Fin N → Index d
  ∃ (A : Fin m → Matrix (T × W) (T × W) K)
    (B : Matrix (T × W) (T × W) K)
    (L : Fin m → Matrix (Fin N → Cell d) (W × W) K),
    (∑ j, kronecker (A j) B * token T ((powerMat X N).map (Rat.castHom K)) *
      L j) = token T (1 : Matrix (W × W) (W × W) K)

lemma lift_solution (X : Matrix (Cell d) (Cell d) ℚ)
    (A : Fin m → Matrix (Fin N → Index d) (Fin N → Index d) ℚ)
    (B : Matrix (Fin N → Index d) (Fin N → Index d) ℚ)
    (L : Fin m → Matrix (Fin N → Cell d) ((Fin N → Index d) × (Fin N → Index d)) ℚ)
    (h : (∑ j, kronecker (A j) B * powerMat X N * L j) = 1) :
    feasible K T X N m := by
  let φ := Rat.castHom K
  let E := (1 : Matrix T T K)
  refine ⟨fun j => kronecker E ((A j).map φ), kronecker E (B.map φ),
    fun j => (L j).map φ, ?_⟩
  have he := congrArg φ.mapMatrix h
  rw [map_sum, map_one] at he
  have eq := congrArg (token T) he
  rw [tok_sum] at eq
  rw [← eq]
  apply Finset.sum_congr rfl
  intro j _
  have hK : (kronecker (A j) B).map φ = kronecker ((A j).map φ) (B.map φ) := by
    ext i l
    simp [kronecker]
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, hK, tok_out, tok_in]

/-- Every blended output factors through the same number of symmetric slice coordinates. -/
lemma blend_factor (d k : ℕ) (c : Bool) :
    ∃ (D : Matrix (Cell d) (Slot d c) ℚ) (Z : Matrix (Slot d c) (Cell d) ℚ),
      blend d c k = D * Z := by
  obtain ⟨D,Z,h⟩ := polar_factor d c
  let f (x : Cell d) := (1 + (k:ℚ))⁻¹ + (1 - (1 + (k:ℚ))⁻¹) * weight x
  refine ⟨diagonal f * D,Z,?_⟩
  rw [Matrix.mul_assoc, ← h]
  ext x y
  simp only [Matrix.diagonal_mul,f,blend,triangular,Matrix.of_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

section Dimensions
variable {K T : Type} [Field K] [DecidableEq T] [Nonempty T]

lemma output_bound (X : J → Matrix ((T × I) × (T × I)) O K)
    (Y : J → Matrix O (I × I) K)
    (h : (∑ j, X j * Y j) = token T (1 : Matrix (I × I) (I × I) K)) :
    Fintype.card I * Fintype.card I ≤ Fintype.card J * Fintype.card O := by
  classical
  let t := Classical.arbitrary T
  let A : Matrix (I × I) (J × O) K := Matrix.of fun i p => X p.1 ((t,i.1),(t,i.2)) p.2
  let B : Matrix (J × O) (I × I) K := Matrix.of fun p q => Y p.1 p.2 q
  have e : A * B = 1 := by
    ext ⟨a,b⟩ q
    simpa [A,B,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply,token] using
      congrArg (fun M => M ((t,a),(t,b)) q) h
  have r := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rwa [e,Matrix.rank_one,Fintype.card_prod,Fintype.card_prod] at r
end Dimensions

lemma blend_lower [Nonempty T] {k : ℕ} (h : feasible K T (blend d c k) N m) :
    ceiling d c N ≤ m := by
  obtain ⟨A,B,L,h⟩ := h
  obtain ⟨D,Z,e⟩ := blend_factor d k c
  let φ := Rat.castHom K
  let X (j : Fin m) := kronecker (A j) B * token T ((powerMat D N).map φ)
  let Y (j : Fin m) := (powerOut Z N).map φ * L j
  have r := output_bound X Y (by
    rw [e,power_out,Matrix.map_mul,tok_out] at h
    simpa only [X,Y,φ,Matrix.mul_assoc] using h)
  rw [ceiling_le]
  simpa only [Fintype.card_fun,Fintype.card_fin,Index,slots,count] using r

/-- The ordinary or row-centering projection at the output. -/
def projected (d : ℕ) (c : Bool) : Matrix (Index d) (Index d) ℚ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if c then 1/((d+2:ℕ):ℚ) else 0

def reflectUnit (x : Cell d) : Matrix (Index d) (Index d) ℚ :=
  Matrix.of fun i j => if x = (min i j, max i j) then 1 else 0

lemma reflect_apply (x y i j : Index d) :
    reflectUnit (x,y) i j =
      (if x ≤ y ∧ i = x ∧ j = y then 1 else 0) +
      (if x < y ∧ i = y ∧ j = x then 1 else 0) := by
  simp only [reflectUnit, Matrix.of_apply, Prod.mk.injEq]
  rcases le_total i j with h|h
  · rw [min_eq_left h, max_eq_right h]
    simp only [← Fin.val_inj, Fin.le_def, Fin.lt_def] at *
    split_ifs <;> norm_num <;> omega
  · rw [min_eq_right h, max_eq_left h]
    simp only [← Fin.val_inj, Fin.le_def, Fin.lt_def] at *
    split_ifs <;> norm_num <;> omega

/-- The weights reflect each product matrix unit before applying the projection. -/
theorem triangular_entry (d : ℕ) (c : Bool) (x : Cell d) (i j : Index d) :
    triangular d c x (i,j) = (reflectUnit x * projected d c) i j := by
  obtain ⟨x,y⟩ := x
  rw [Matrix.mul_apply]
  simp only [reflect_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  have one (P : Prop) [Decidable P] (z : Index d) :
      (∑ r : Index d, if P ∧ r = z then (1:ℚ) * projected d c r j else 0) =
        if P then projected d c z j else 0 := by
    by_cases h : P <;> simp [h]
  simp only [← and_assoc, one, show i = x ↔ x = i from eq_comm, show i = y ↔ y = i from eq_comm]
  rcases lt_trichotomy x y with h|h|h
  · simp only [triangular,weight,polar,Matrix.of_apply,projected,h,h.le,ite_true,true_and]
    push_cast
    ring
  · subst y
    simp only [triangular,weight,polar,Matrix.of_apply,projected,lt_self_iff_false,
      le_refl,false_and,true_and,ite_false,ite_true]
    push_cast
    ring
  · simp [triangular,weight,not_le.mpr h, not_lt.mpr h.le, ne_of_gt h]



/-- A single modular condition gives the exact minimum simultaneously for all
positive powers, all nonempty token alphabets and every field of characteristic zero. -/
theorem exact_blend [Nonempty T] {p k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hp : p.Prime) (hk : p ∣ k) (hs : ¬p ∣ 2*(d+2)) :
    feasible K T (blend d c k) N m ↔ ceiling d c N ≤ m := by
  refine ⟨blend_lower K T, fun hm => ?_⟩
  have hi := ((integerAllPowers d N hd hN c m Unit).2).mpr hm
  obtain ⟨A,B,L,e⟩ := rational_upper hi hp hk hs
  exact lift_solution K T (blend d c k) A B L e

/-- At actual width 64 the sequence of parameters 1/(1+3j) has the
symmetric recovery threshold for every j and at every positive power. -/
theorem width64 [Nonempty T] (j : ℕ) (hN : 1 ≤ N) :
    feasible K T (blend 62 c (3*j)) N m ↔ ceiling 62 c N ≤ m := by
  exact exact_blend K T (p := 3) (by decide) hN (by decide) (dvd_mul_right 3 j) (by decide)

/-- At parameter 1/10, the centered tenth power at width 64 needs exactly
882 labels over the reals, even with arbitrary token mixing. -/
theorem tenth [Nonempty T] (m : ℕ) :
    feasible ℝ T ((1 / 10 : ℚ) • polar 62 true + (9 / 10 : ℚ) • triangular 62 true)
      10 m ↔ 882 ≤ m := by
  have hb : blend 62 true 9 =
      (1 / 10 : ℚ) • polar 62 true + (9 / 10 : ℚ) • triangular 62 true := by
    unfold blend
    rw [show (1 + (9:ℕ) : ℚ)⁻¹ = 1 / 10 by norm_num, show (1 - 1 / 10 : ℚ) = 9 / 10 by norm_num]
  rw [← hb]
  have h : ceiling 62 true 10 = 882 := by decide
  rw [← h]
  exact width64 ℝ T 3 (by decide)

end PLGAInterpolation
