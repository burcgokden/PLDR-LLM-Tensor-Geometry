module

public import SliceCore.Source

/-! Local maps on the rational tensor. The token type is arbitrary, including
the full word of tokens. Only input one and the output see the label. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix Finset
variable {I O J K T : Type} {d N m : ℕ} {c : Bool}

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

theorem tok_out [DecidableEq T] [Fintype O] {R : Type} [Semiring R]
    (V : Matrix (I × I) O R) (Y : Matrix O J R) :
    token T (V * Y) = token T V * Y := by
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩ a
  by_cases h : s = t <;> simp [token,h,Matrix.mul_apply]

theorem tok_in [Fintype T] [DecidableEq T] [Fintype I] {R : Type} [CommSemiring R]
    (A B : Matrix I I R) (V : Matrix (I × I) O R) :
    token T (kronecker A B * V) =
      kronecker (kronecker (1 : Matrix T T R) A) (kronecker (1 : Matrix T T R) B) *
        token T V := by
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩ a
  by_cases h : s = t <;>
    simp [token,h,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem tok_sum [DecidableEq T] [Fintype J] {R : Type} [AddCommMonoid R]
    (X : J → Matrix (I × I) O R) : token T (∑ j, X j) = ∑ j, token T (X j) := by
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩ a
  by_cases h : s = t <;> simp [token,h,Matrix.sum_apply]

theorem cut [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    [DecidableEq T] [Nonempty T]
    (X : J → Matrix ((T × I) × (T × I)) K ℚ) (Y : J → Matrix K (I × I) ℚ)
    (h : (∑ j, X j * Y j) = token T (1 : Matrix (I × I) (I × I) ℚ)) :
    Fintype.card I * Fintype.card I ≤ Fintype.card J * Fintype.card K := by
  classical
  let t := Classical.arbitrary T
  let A : Matrix (I × I) (J × K) ℚ := Matrix.of fun i p => X p.1 ((t,i.1),(t,i.2)) p.2
  let B : Matrix (J × K) (I × I) ℚ := Matrix.of fun p q => Y p.1 p.2 q
  have e : A * B = 1 := by
    ext ⟨a,b⟩ q
    simpa [A,B,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply,token] using
      congrArg (fun M => M ((t,a),(t,b)) q) h
  have r := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rwa [e,Matrix.rank_one,Fintype.card_prod,Fintype.card_prod] at r

theorem site_lower [Fintype T] [DecidableEq T] [Nonempty T]
    (h : SiteRecovery T d c N m) : ceiling d c N ≤ m := by
  obtain ⟨A,B,L,h⟩ := h
  obtain ⟨D,Z,e⟩ := polar_factor d c
  let X (j : Fin m) := kronecker (asRat (A j)) (asRat B) * token T (powerMat D N)
  let Y (j : Fin m) := powerOut Z N * asRat (L j)
  have r := cut X Y (by
    rw [e,power_out,tok_out] at h
    simpa only [X,Y,Matrix.mul_assoc] using h)
  rw [ceiling_le]
  simpa only [Fintype.card_fun,Fintype.card_fin,Index,slots,count] using r

end IntegralSlices
