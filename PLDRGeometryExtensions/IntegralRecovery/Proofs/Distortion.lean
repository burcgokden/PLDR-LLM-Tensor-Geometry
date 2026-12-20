module
public import Proofs.TwoErrors
public import SliceCore.Recover
public import SliceCore.Gap

/-! Theorem C.2 in the original product coordinates. The true width is d+2.
The two switches restrict site maps to integers and turn off the divisible error. -/
@[expose] public section
noncomputable section
namespace PLGADistortion
open Matrix Finset IntegralSlices

abbrev W (d N : ℕ) := Fin N → Index d
abbrev O (d N : ℕ) := Fin N → Cell d
abbrev Out (T I : Type) (R : Type) := Matrix ((T × I) × (T × I)) (I × I) R
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq T]
  {d N m a b : ℕ} {c ints noG : Bool}

def allowed (ints : Bool) (A : Matrix I J ℝ) : Prop :=
  ints = true → ∃ M : Matrix I J ℤ, A = castZ M

def source (T : Type) [DecidableEq T] (d N : ℕ) (c : Bool) :=
  token T ((powerMat (polar d c) N).map (Rat.castHom ℝ))

def imageOf (d N m : ℕ) (c ints : Bool) (Z : Out T (W d N) ℝ) : Prop :=
  ∃ (A : Fin m → Matrix (T × W d N) (T × W d N) ℝ)
    (B : Matrix (T × W d N) (T × W d N) ℝ)
    (L : Fin m → Matrix (O d N) (W d N × W d N) ℝ),
    (∀ j, allowed ints (A j)) ∧ allowed ints B ∧ (∀ j, allowed ints (L j)) ∧
    Z = ∑ j, kronecker (A j) B * source T d N c * L j

def slice {R : Type} (X : Out T I R) (t u : T) :=
  X.submatrix (fun p : I × I => ((t,p.1),(u,p.2))) id

def errorMass (E : Out T I ℝ) := ∑ t, ∑ u, mass (slice E t u)

def normSq (T I : Type) [Fintype T] [Fintype I] : ℝ :=
  Fintype.card T * (Fintype.card (I × I) : ℝ)

def lossSet (T : Type) [DecidableEq T] [Fintype T] (d N m a b : ℕ) (c ints noG : Bool) : Set ℝ :=
  {x | ∃ (Z H : Out T (W d N) ℤ) (D E : Out T (W d N) ℝ),
    imageOf d N m c ints D ∧ castZ Z = (2:ℝ)^b • D ∧
    (noG = true → H = 0) ∧
    token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℝ) =
      D + (2:ℝ)^a • castZ H + E ∧
    x = errorMass E / normSq T (W d N)}

def distortion (T : Type) [DecidableEq T] [Fintype T] (d N m a b : ℕ) (c ints noG : Bool) :=
  sInf (lossSet T d N m a b c ints noG)

def density (d : ℕ) (c : Bool) : ℝ := count d c / (((d:ℝ)+2)^2)

def ideal (d N m : ℕ) (c : Bool) : ℝ := max 0 (1-(m:ℝ)*density d c ^ N)

lemma factor_rank {K P L : Type} [Fintype P] [Fintype L]
    (X : J → Matrix K P ℝ) (Y : J → Matrix P L ℝ) :
    (∑ j, X j * Y j).rank ≤ Fintype.card J * Fintype.card P := by
  let A : Matrix K (J × P) ℝ := Matrix.of fun i u => X u.1 i u.2
  let B : Matrix (J × P) L ℝ := Matrix.of fun u i => Y u.1 u.2 i
  have h : (∑ j, X j * Y j) = A * B := by
    ext i j
    simp [A,B,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [h,← Fintype.card_prod]
  exact (rank_mul_le_left A B).trans (rank_le_card_width A)

lemma image_rank {D : Out T (W d N) ℝ} (h : imageOf d N m c ints D) :
    D.rank ≤ m * count d c ^ N := by
  obtain ⟨A,B,L,_,_,_,rfl⟩ := h
  obtain ⟨U,V,e⟩ := polar_factor d c
  let φ := Rat.castHom ℝ
  let X (j : Fin m) := kronecker (A j) B * token T ((powerMat U N).map φ)
  let Y (j : Fin m) := (powerOut V N).map φ * L j
  have ht := factor_rank X Y
  unfold source
  rw [e,power_out,Matrix.map_mul,tok_out]
  simpa only [X,Y,φ,Matrix.mul_assoc,Fintype.card_fin,Fintype.card_fun,slots,count] using ht

lemma not_negative {x : ℝ} (h : x ∈ lossSet T d N m a b c ints noG) : 0 ≤ x := by
  obtain ⟨_,_,_,E,_,_,_,_,rfl⟩ := h
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _)
    (by unfold normSq; positivity)

lemma dim_formula (d N : ℕ) (c : Bool) :
    density d c ^ N * (Fintype.card (W d N × W d N) : ℝ) = count d c ^ N := by
  simp only [density,W,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,div_pow]
  rw [← pow_mul, mul_comm 2 N, pow_mul]
  field_simp

variable [Nonempty T]
lemma norm_pos (T I : Type) [Fintype T] [Fintype I] [Nonempty T] [Nonempty I] :
    0 < normSq T I := by unfold normSq; positivity

lemma finite_lower {x : ℝ} (ha : 0 < a) (h : x ∈ lossSet T d N m a b c ints noG) :
    ideal d N m c - (2*b:ℝ)/a ≤ x := by
  have hn := not_negative h
  obtain ⟨Z,H,D,E,hD,hz,_,he,rfl⟩ := h
  let n : ℝ := Fintype.card (W d N × W d N)
  have conv : castZ (Z + (2:ℤ)^(a+b) • H) = (2:ℝ)^b • (token T 1 - E) := by
    rw [he,add_sub_cancel_right,smul_add,← hz,smul_smul,← pow_add,add_comm b a]
    ext i j
    simp only [castZ,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have diag (t : T) :
      (1-m*density d c ^ N - (2*b:ℝ)/a)*n ≤ ∑ u, mass (slice E t u) := by
    have hc : castZ (slice Z t t + (2:ℤ)^(a+b) • slice H t t) =
        (2:ℝ)^b • (1-slice E t t) := by
      have h1 : slice (token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℝ)) t t = 1 := by
        ext i j; simp [slice,token]
      rw [← h1]
      exact congrArg (fun M => slice M t t) conv
    have lr := two_errors (slice Z t t) (slice H t t) a b ha _ hc
    have hr : (castZ (slice Z t t)).rank ≤ m*count d c^N := by
      refine (rank_submatrix_le (castZ Z) (fun p : W d N × W d N => ((t,p.1),(t,p.2))) id).trans ?_
      rw [hz,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by positivity))]
      exact image_rank hD
    have hr' : ((castZ (slice Z t t)).rank : ℝ) ≤ m*(count d c : ℝ)^N := by exact_mod_cast hr
    refine le_trans ?_ (single_le_sum (f := fun u => mass (slice E t u))
      (fun _ _ => mass_nonneg _) (mem_univ t))
    rw [sub_mul,sub_mul,one_mul,mul_assoc,show density d c ^ N * n = _ from dim_formula d N c]
    unfold n; linarith
  have hall := sum_le_sum (s := univ) (fun t _ => diag t)
  rw [sum_const,card_univ,nsmul_eq_mul] at hall
  rw [ideal,sub_le_iff_le_add]
  refine max_le (by linarith [show (0:ℝ) ≤ 2*b/a by positivity]) ?_
  rw [← sub_le_iff_le_add,le_div_iff₀ (norm_pos T (W d N))]
  unfold normSq errorMass
  unfold n at hall
  convert hall using 1
  ring

end PLGADistortion
