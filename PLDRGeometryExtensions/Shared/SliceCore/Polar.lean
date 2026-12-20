module

public import SliceCore.Capacity

/-! Polarization with and without right centering, with rational coefficients.
Rows of each flattening index the two input features. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix Finset
variable {d : ℕ} {c : Bool} {I O J : Type}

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

def powerOut (X : Matrix O J ℚ) (N : ℕ) : Matrix (Fin N → O) (Fin N → J) ℚ :=
  Matrix.of fun a b => ∏ i, X (a i) (b i)

theorem rat_mul [Fintype J] (A : Matrix I J ℤ) (B : Matrix J O ℤ) :
    asRat (A * B) = asRat A * asRat B := by exact Matrix.map_mul

theorem rat_kronecker {T U : Type} (A : Matrix T U ℤ) (B : Matrix I J ℤ) :
    asRat (kronecker A B) = kronecker (asRat A) (asRat B) := by
  ext ⟨_,_⟩ ⟨_,_⟩
  simp [asRat]

theorem power_flat (V : Slice O I) (N : ℕ) :
    asRat (flat (words V N)) = powerMat (asRat (flat V)) N := by
  ext ⟨_,_⟩ _
  simp [asRat,flat,words,powerMat]

theorem power_out [Fintype O] (X : Matrix (I × I) O ℚ) (M : Matrix O J ℚ) (N : ℕ) :
    powerMat (X * M) N = powerMat X N * powerOut M N := by
  ext ⟨_,_⟩ _
  simp only [powerMat,powerOut,of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem power_in [Fintype I] (X : Matrix (I × I) O ℚ) (A : Matrix I I ℤ) (N : ℕ) :
    powerMat (kronecker (asRat A) (asRat A) * X) N =
      kronecker (asRat (tensor A N)) (asRat (tensor A N)) * powerMat X N := by
  ext ⟨_,_⟩ _
  simp only [powerMat,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker,kroneckerMap_apply,
    Fintype.prod_sum,Finset.prod_mul_distrib,tensor,asRat,Matrix.map_apply,map_prod]

theorem polar_test (T : Matrix (Cell d) O ℤ) (b : O) (x y : Index d) :
    (polar d c * asRat T) (x,y) b =
      (((T (x,y) b : ℚ) - (if c then (↑(∑ j, T (x,j) b) : ℚ) / (d+2 : ℕ) else 0)) +
       ((T (y,x) b : ℚ) - (if c then (↑(∑ j, T (y,j) b) : ℚ) / (d+2 : ℕ) else 0))) / 2 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type,polar,of_apply,
    div_mul_eq_mul_div,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,← Finset.sum_div,
    asRat,Matrix.map_apply,Int.coe_castRingHom]
  cases c <;> simp [sub_mul,ite_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem congruence (F W : Matrix I I ℤ) [Fintype I] (X : Matrix (I × I) O ℚ)
    (b : O) (h : ∀ i j, X (i,j) b = F i j) (x y : I) :
    (kronecker (asRat W) (asRat W) * X) (x,y) b = (W * F * Wᵀ) x y := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker,kroneckerMap_apply,asRat,Matrix.map_apply,h,
    transpose_apply,Int.cast_sum,Int.cast_mul,Int.coe_castRingHom,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end IntegralSlices
