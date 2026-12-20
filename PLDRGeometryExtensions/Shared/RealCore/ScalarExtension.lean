module

public import SliceCore.Regions
public import RealCore.Rate

/-! Extension of scalars, regrouping of feature words and packing of
the shared label. The token coordinates can mix arbitrarily. -/
@[expose] public section
noncomputable section
namespace PLDR.Wires
open Matrix Finset Slices
open scoped Kronecker
namespace ScalarExtension

variable {I S J K O W : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype K] [Fintype O]
    [DecidableEq I] [DecidableEq J] [DecidableEq S] [DecidableEq K]

omit [DecidableEq I] in
theorem pack (X : PairMatrix I)
    (A : J → Mat (S × I)) (B : Mat (S × I)) (L : J → PairMatrix I) :
    let F := Matrix.of fun (u : S × I) (v : S × J × I) => A v.2.1 u (v.1,v.2.2)
    let R := Matrix.of fun (p : J × I × I) (q : I × I) => L p.1 p.2 q
    (F ⊗ₖ B) * tokenBlocks (1 : Mat S) (attachWire J X) * R =
      ∑ j, (A j ⊗ₖ B) * tokenBlocks (1 : Mat S) X * L j := by
  intro F R
  have a (r : (S × I) × (S × I)) (j : J) (p : I × I) :
      ((F ⊗ₖ B) * tokenBlocks (1 : Mat S) (attachWire J X)) r (j,p) =
      ((A j ⊗ₖ B) * tokenBlocks (1 : Mat S) X) r p := by
    simp [F,tokenBlocks,attachWire,Matrix.mul_apply,Fintype.sum_prod_type,
      mul_ite,Matrix.one_apply]
  ext r q
  simp only [Matrix.mul_apply (M := (_ ⊗ₖ _) * _) (N := R), Fintype.sum_prod_type,
    Matrix.sum_apply,R,of_apply,a]
  exact sum_congr rfl fun j _ => by rw [Matrix.mul_apply,Fintype.sum_prod_type]

omit [DecidableEq J] in
theorem reindex_equation (X : Matrix (K × K) O ℚ) (Y : PairMatrix I)
    (e : I ≃ K) (f : (I × I) ≃ O)
    (he : ∀ a b i j, (X (e a,e b) (f (i,j)) : ℝ) = Y (a,b) (i,j))
    (A : J → Matrix (S × K) (S × K) ℚ) (B : Matrix (S × K) (S × K) ℚ)
    (L : J → Matrix O (K × K) ℚ)
    (h : (∑ j, kronecker (A j) B * IntegralSlices.token S X * L j) =
      IntegralSlices.token S (1 : Matrix (K × K) (K × K) ℚ)) :
    ∃ (A' : J → Mat (S × I)) (B' : Mat (S × I)) (L' : J → PairMatrix I),
      (∑ j, (A' j ⊗ₖ B') * tokenBlocks (1 : Mat S) Y * L' j) =
        tokenBlocks (1 : Mat S) (blockSlices (full I)) := by
  let φ := Rat.castHom ℝ
  let u := (Equiv.refl S).prodCongr e
  let v := u.prodCongr u
  let w := e.prodCongr e
  have p : tokenBlocks (1 : Mat S) Y =
      ((IntegralSlices.token S X).map φ).submatrix v f := by
    ext ⟨⟨s,a⟩,⟨t,b⟩⟩ ⟨i,j⟩
    by_cases hs : s = t <;>
      simp [tokenBlocks,IntegralSlices.token,Matrix.one_apply,hs,v,u,φ,he]
  have q : tokenBlocks (1 : Mat S) (blockSlices (full I)) =
      ((IntegralSlices.token S (1 : Matrix (K × K) (K × K) ℚ)).map φ).submatrix v w := by
    rw [full_slices]
    ext ⟨⟨s,a⟩,⟨t,b⟩⟩ ⟨i,j⟩
    by_cases hs : s = t <;>
      simp [tokenBlocks,IntegralSlices.token,Matrix.one_apply,hs,v,w,u,φ]; split_ifs <;> simp_all
  refine ⟨fun j => ((A j).map φ).submatrix u u, (B.map φ).submatrix u u,
    fun j => ((L j).map φ).submatrix f w,?_⟩
  rw [p,q,← h]
  have a (j : J) :
      (((A j).map φ).submatrix u u ⊗ₖ (B.map φ).submatrix u u) =
        ((kronecker (A j) B).map φ).submatrix v v := by
    ext x y
    simp [v]
  simp only [a,Matrix.submatrix_mul_equiv,← Matrix.map_mul]
  ext x y
  simp [Matrix.sum_apply, Matrix.mul_apply,φ]

variable {d N m : ℕ} {c : Bool}

theorem single_entry (e : I ≃ IntegralSlices.Index d) (c : Bool) (a b i j : I) :
    (IntegralSlices.polar d c (e a,e b) (e i,e j) : ℝ) =
    blockSlices (polar (if c then centering I else 1)) (a,b) (i,j) := by
  have hd : Fintype.card I = d+2 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  cases c <;> simp [IntegralSlices.polar,blockSlices,polar,mid,wire_apply,swapped,centering,
      Matrix.one_apply,hd,eq_comm] <;> split_ifs <;> simp_all

theorem transfer (e : I ≃ IntegralSlices.Index d)
    (h : IntegralSlices.SiteRecovery S d c N m) :
    possible S (power (blockSlices (polar (if c then centering I else 1))) N) m := by
  let a := Equiv.arrowCongr (Equiv.refl (Fin N)) e
  let b : ((Fin N → I) × (Fin N → I)) ≃ (Fin N → IntegralSlices.Cell d) :=
    (a.prodCongr a).trans (Equiv.arrowProdEquivProdArrow (Fin N)
      (fun _ => IntegralSlices.Index d) (fun _ => IntegralSlices.Index d)).symm
  let Y := power (blockSlices (polar (if c then centering I else 1))) N
  have he (x y i j : Fin N → I) :
      (IntegralSlices.powerMat (IntegralSlices.polar d c) N (a x,a y) (b (i,j)) : ℝ) =
        Y (x,y) (i,j) := by
    simp only [Y,IntegralSlices.powerMat,power,of_apply,Rat.cast_prod]
    exact prod_congr rfl fun k _ => single_entry e c (x k) (y k) (i k) (j k)
  obtain ⟨A,B,L,h⟩ := h
  obtain ⟨F,G,R,hR⟩ := reindex_equation _ Y a b he (fun j => IntegralSlices.asRat (A j))
    (IntegralSlices.asRat B) (fun j => IntegralSlices.asRat (L j)) h
  refine ⟨Matrix.of fun u v => F v.2.1 u (v.1,v.2.2),G,
    (Matrix.of fun p q => R p.1 p.2 q)ᵀ,?_⟩
  rw [Matrix.transpose_transpose]
  exact (pack Y F G R).trans hR

end ScalarExtension
end PLDR.Wires
