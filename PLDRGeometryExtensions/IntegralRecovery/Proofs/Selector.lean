module
public import Proofs.Distortion

/-! Retaining a set of first-feature rows gives a partial identity at every token. -/
@[expose] public section
noncomputable section
namespace PLGADistortion
open Matrix Finset IntegralSlices
variable {I J K T : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype T]
  [DecidableEq I] [DecidableEq T] {d N m a b : ℕ} {c ints noG : Bool}

def selector (s : Finset I) : Matrix (I × I) (I × I) ℤ :=
  Matrix.of fun i j => if i.1 ∈ s then (1 : Matrix (I × I) (I × I) ℤ) i j else 0

lemma partial_preimages {V : Slice K I} {s : Finset I} (h : Covers V J (↥s)) :
    ∃ (A : J → Matrix I I ℤ) (L : J → Matrix K (I × I) ℤ),
      (∑ j, kronecker (A j) (1 : Matrix I I ℤ) * flat V * L j) = selector s := by
  obtain ⟨A,hA⟩ := h
  choose z hz using fun a : I × I => hA (fun u y =>
    (1 : Matrix (I × I) (I × I) ℤ) (u.val,y) a)
  refine ⟨fun j => Matrix.of fun u x => if h : u ∈ s then A j ⟨u,h⟩ x else 0,
    fun j => Matrix.of fun o a => z a j o,?_⟩
  simp only [Matrix.mul_assoc]
  ext ⟨x,y⟩ a
  by_cases hx : x ∈ s
  · simpa [selector,hx,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,flat,
      Matrix.one_apply,mul_ite,ite_mul,action] using hz a ⟨x,hx⟩ y
  · simp [selector,hx,Matrix.sum_apply,Matrix.mul_apply]

lemma selected {s : Finset (W d N)} (h : Covers (words (block d c) N) (Fin m) (↥s)) :
    imageOf d N m c ints (token T (castZ (selector s))) := by
  obtain ⟨A,L,e⟩ := partial_preimages h
  obtain ⟨U,M,hw⟩ := word_extract d N c
  let I := W d N
  have eq :
      (∑ j, kronecker (asRat (A j * U)) (asRat U) * powerMat (polar d c) N *
        asRat (M * L j)) = asRat (selector s) := by
    have h1 :
        (∑ j, kronecker (asRat (A j)) (1 : Matrix I I ℚ) *
          asRat (flat (words (block d c) N)) * asRat (L j)) = asRat (selector s) := by
      ext i a
      simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,asRat,apply_ite,
        Fintype.sum_prod_type] using congrArg (fun X => (Int.castRingHom ℚ) (X i a)) e
    rw [← h1,hw]
    apply Finset.sum_congr rfl
    intro j _
    rw [rat_mul,rat_mul]
    have hk : kronecker (asRat (A j) * asRat U) (asRat U) =
        kronecker (asRat (A j)) (1 : Matrix I I ℚ) * kronecker (asRat U) (asRat U) := by
      simpa only [kronecker,Matrix.one_mul] using
        Matrix.mul_kronecker_mul (asRat (A j)) (asRat U) (1 : Matrix I I ℚ) (asRat U)
    rw [hk]
    simp only [Matrix.mul_assoc]
  let A' (j : Fin m) := kronecker (1 : Matrix T T ℤ) (A j * U)
  let B := kronecker (1 : Matrix T T ℤ) U
  refine ⟨fun j => castZ (A' j),castZ B,fun j => castZ (M * L j),
    fun j _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun j _ => ⟨_,rfl⟩,?_⟩
  have eT := congrArg (token T) eq
  rw [tok_sum] at eT
  simp only [tok_out] at eT
  ext ⟨⟨t,x⟩,⟨u,y⟩⟩ a
  simpa [A',B,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,asRat,castZ,source,
    token,apply_ite,Fintype.sum_prod_type] using
    congrArg (fun X => (Rat.castHom ℝ) (X ((t,x),(u,y)) a)) eT.symm

omit [DecidableEq I] [DecidableEq T] in
lemma slice_mass (E : Out T I ℝ) : errorMass E = mass E := by
  simp only [errorMass,mass,slice,submatrix_apply,id_eq]
  conv_lhs =>
    arg 2; ext t
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]

omit [DecidableEq I] in
lemma token_mass (A : Matrix (I × I) (I × I) ℝ) :
    errorMass (token T A) = Fintype.card T * mass A := by
  have aux (t u : T) : slice (token T A) t u = if t = u then A else 0 := by
    ext i j; split <;> simp_all [slice,token]
  simp [errorMass,aux,apply_ite mass,show mass (0 : Matrix (I × I) (I × I) ℝ) = 0 by simp [mass]]

lemma target_mass (T I : Type) [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq T] :
    mass (token T (1 : Matrix (I × I) (I × I) ℝ)) = normSq T I := by
  rw [← slice_mass,token_mass]
  simp [normSq,mass,Matrix.one_apply,ite_pow]

lemma lost (s : Finset I) :
    mass (1 - castZ (selector s)) = (Fintype.card I - (s.card:ℝ))*Fintype.card I := by
  unfold mass
  rw [sum_comm,Fintype.sum_prod_type]
  have row (x y : I) : (∑ j, ((1 - castZ (selector s)) (x,y) j)^2) =
      if x ∈ sᶜ then (1:ℝ) else 0 := by
    by_cases h : x ∈ s <;> simp [castZ,selector,h,Matrix.one_apply,ite_pow]
  simp only [row,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [sum_boole,show univ.filter (fun x => x ∈ sᶜ) = sᶜ by ext; simp,card_compl,Nat.cast_sub (card_le_univ _),mul_comm]

lemma member [Nonempty T] {s : Finset (W d N)}
    (h : Covers (words (block d c) N) (Fin m) (↥s)) :
    1 - (s.card:ℝ) / Fintype.card (W d N) ∈ lossSet T d N m a b c ints noG := by
  refine ⟨(2:ℤ)^b • token T (selector s),0,_,token T (1 - castZ (selector s)),
    selected h,?_,fun _ => rfl,?_,?_⟩
  · ext ⟨⟨t,x⟩,⟨u,y⟩⟩ j
    by_cases h : t = u <;> simp [castZ,token,h]
  · ext ⟨⟨t,x⟩,⟨u,y⟩⟩ j
    by_cases h : t = u <;> simp [castZ,token,h]
  · rw [token_mass,lost,normSq,Fintype.card_prod,Nat.cast_mul]
    have ht : (Fintype.card T:ℝ) ≠ 0 := by positivity
    have hi : (Fintype.card (W d N):ℝ) ≠ 0 := by positivity
    field_simp

end PLGADistortion
