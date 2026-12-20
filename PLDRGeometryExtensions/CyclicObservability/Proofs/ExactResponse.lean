module
public import Proofs.Wire
public import RealCore.Square.AllPowers

/-! Transfer between response tensor powers and the matrix convention
of the Gram recovery theorem. -/
@[expose] public section
noncomputable section
namespace PLDR.Bridge
open Matrix Wires Wires.Slices Visible Finset
open scoped Kronecker

variable {B I : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {N m : ℕ}

abbrev Words (I : Type) (N : ℕ) := Fin N → I
abbrev Pairs (I : Type) (N : ℕ) := Words I N × Words I N
abbrev Blocks (B I : Type) (N : ℕ) := Words B N × Words I N

def split (B I : Type) (N : ℕ) : Word B I N ≃ Blocks B I N :=
  Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => B) (fun _ => I)

def read (I : Type) [Fintype I] (N : ℕ) :
    OutputPower (Mat I) N ≃ₗ[ℝ] (Pairs I N → ℝ) :=
  (Basis.piTensorProduct (fun _ : Fin N => Matrix.stdBasis ℝ I I)).equivFun.trans
    (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (split I I N))

omit [DecidableEq I] in
theorem read_value (A : Fin N → Mat I) (p : Pairs I N) :
    read I N (PiTensorProduct.tprod ℝ A) p = ∏ i, A i (p.1 i) (p.2 i) := by
  change (Basis.piTensorProduct (fun _ : Fin N => Matrix.stdBasis ℝ I I)).repr
    (PiTensorProduct.tprod ℝ A) ((split I I N).symm p) = _
  rw [Basis.piTensorProduct_repr_tprod_apply]
  apply prod_congr rfl
  intro i _
  change (Matrix.stdBasis ℝ I I).repr (A i) (p.1 i,p.2 i) = _
  simp [Matrix.stdBasis]

def asBlocks (U : Matrix B I ℝ → Matrix B I ℝ → Mat I) (N : ℕ) :
    Matrix (Blocks B I N × Blocks B I N) (Pairs I N) ℝ :=
  Matrix.of fun r p => read I N (coefficients U N
    ((split B I N).symm r.1) ((split B I N).symm r.2)) p

omit [Fintype B] in
theorem block_of (U : Matrix B I ℝ → Matrix B I ℝ → Mat I)
    (Z : PairMatrix I)
    (h : ∀ (s t : B) (x y i j : I), U (single s x 1) (single t y 1) i j =
      if s = t then Z (x,y) (i,j) else 0) :
    asBlocks U N = tokenBlocks (1 : Mat (Words B N)) (power Z N) := by
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩ ⟨i,j⟩
  simp only [asBlocks,of_apply,coefficients,read_value,tokenBlocks,power,Matrix.one_apply]
  change (∏ k, U (single (s k) (x k) 1) (single (t k) (y k) 1) (i k) (j k)) = _
  simp only [h]
  by_cases hs : s = t
  · subst t; simp
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp hs
    rw [ite_eq_right hs,zero_mul]
    exact Finset.prod_eq_zero (mem_univ k) (ite_eq_right hk)

theorem full_blocks :
    asBlocks (fun X Y : Matrix B I ℝ => Xᵀ * Y) N =
      tokenBlocks (1 : Mat (Words B N)) (blockSlices (full (Words I N))) := by
  rw [block_of _ (1 : PairMatrix I) ?_,full_slices]
  · congr 1
    ext ⟨x,y⟩ ⟨i,j⟩
    simp only [power,of_apply,Matrix.one_apply]
    by_cases h : (x,y) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp
    · rw [ite_eq_right h]
      have a : ∃ k, (x k,y k) ≠ (i k,j k) := by
        by_contra! ha
        exact h (Prod.ext (funext fun k => (Prod.mk.inj (ha k)).1)
          (funext fun k => (Prod.mk.inj (ha k)).2))
      obtain ⟨k,hk⟩ := a
      exact prod_eq_zero (mem_univ k) (ite_eq_right hk)
  · intro s t x y i j
    rw [transpose_single]
    by_cases h : s = t
    · subst t
      simp [single_mul_single_same,Matrix.single_apply,Matrix.one_apply]
    · simp [single_mul_single_of_ne _ _ _ _ h,h]

theorem centered_blocks :
    asBlocks (centered (B := B) (I := I)) N =
      tokenBlocks (1 : Mat (Words B N)) (power (blockSlices (polar (centering I))) N) := by
  apply block_of
  intro s t x y i j
  rw [centered,transpose_single]
  by_cases h : s = t
  · subst t
    have a : 1-average I = centering I := by ext; simp [centering,average,Matrix.one_apply]
    rw [a,single_mul_single_same,one_mul,symPart,transpose_single,Matrix.smul_mul,Matrix.add_mul]
    by_cases hx : x = i <;> by_cases hy : y = i <;>
      simp [hx,hy,Matrix.mul_apply,Matrix.single_apply,ite_mul,blockSlices,polar,mid,wire_apply,swapped,
      centering,eq_comm] <;> split_ifs <;> simp_all <;> ring
  · simp [single_mul_single_of_ne _ _ _ _ h,h,symPart]

abbrev EndP (I : Type) (N : ℕ) := Module.End ℝ (OutputPower (Mat I) N)

def out (I : Type) [Fintype I] [DecidableEq I] (N : ℕ) :
    EndP I N ≃ₗ[ℝ] Mat (Pairs I N) :=
  (read I N).conj.trans Matrix.toLin'.symm

def inp (B I : Type) (N : ℕ) : Mat (Word B I N) ≃ Mat (Blocks B I N) :=
  Matrix.reindex (split B I N) (split B I N)

theorem out_apply (L : EndP I N) (v : OutputPower (Mat I) N) :
    (out I N L) *ᵥ read I N v = read I N (L v) := by
  change (Matrix.toLin' (out I N L)) (read I N v) = _
  rw [out,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

theorem evaluation (U : Matrix B I ℝ → Matrix B I ℝ → Mat I)
    (A D : Mat (Word B I N)) (L : EndP I N) (u v : Word B I N) (p : Pairs I N) :
    ((inp B I N A ⊗ₖ inp B I N D) * asBlocks U N * (out I N L)ᵀ)
      (split B I N u,split B I N v) p =
    read I N (∑ x, ∑ y, (A u x * D v y) • L (coefficients U N x y)) p := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (Fintype.sum_equiv (split B I N) _ _ ?_).symm
  intro x
  apply Fintype.sum_equiv (split B I N)
  intro y
  rw [← out_apply]
  simp [inp,Matrix.reindex_apply,asBlocks,Matrix.mul_apply,mulVec,dotProduct,mul_comm]

theorem wire_equation (U : Matrix B I ℝ → Matrix B I ℝ → Mat I)
    (A : Fin m → Mat (Word B I N)) (D : Mat (Word B I N)) (L : Fin m → EndP I N) :
    (∀ u v, (∑ j, ∑ x, ∑ y, (A j u x * D v y) • L j (coefficients U N x y)) =
      coefficients (fun X Y : Matrix B I ℝ => Xᵀ * Y) N u v) ↔
    (∑ j, (inp B I N (A j) ⊗ₖ inp B I N D) * asBlocks U N * (out I N (L j))ᵀ) =
      asBlocks (fun X Y : Matrix B I ℝ => Xᵀ * Y) N := by
  let e := split B I N
  constructor
  · intro h
    ext ⟨a,b⟩ p
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    simp only [e,Matrix.sum_apply,evaluation,← Finset.sum_apply,← map_sum,h]
    simp [asBlocks]
  · intro h u v
    apply (read I N).injective
    funext p
    have a := congrArg (fun M => M (e u,e v) p) h
    simp only [e,Matrix.sum_apply,evaluation,← Finset.sum_apply,← map_sum] at a
    simpa [asBlocks] using a

theorem flatten (U : Matrix B I ℝ → Matrix B I ℝ → Mat I)
    (X : PairMatrix (Words I N)) (h : asBlocks U N = tokenBlocks (1 : Mat (Words B N)) X) :
    Visible.wire U N m ↔ possible (Words B N) X m := by
  let S := Words B N
  let V := Words I N
  constructor
  · rintro ⟨A,D,L,hL⟩
    have e := (wire_equation U A D L).mp hL
    rw [h,full_blocks] at e
    let M := fun j => inp B I N (A j)
    let R := fun j => (out I N (L j))ᵀ
    refine ⟨Matrix.of fun u v => M v.2.1 u (v.1,v.2.2),inp B I N D,
      (Matrix.of fun p q => R p.1 p.2 q)ᵀ,?_⟩
    rw [Matrix.transpose_transpose]
    exact (ScalarExtension.pack X M (inp B I N D) R).trans e
  · rintro ⟨F,G,Q,hQ⟩
    let M (j : Fin m) : Mat (S × V) := Matrix.of fun u v => F u (v.1,j,v.2)
    let R (j : Fin m) : Mat (V × V) := Matrix.of fun p q => Q p (j,q)
    let A := fun j => (inp B I N).symm (M j)
    let D := (inp B I N).symm G
    let L := fun j => (out I N).symm (R j)
    refine ⟨A,D,L,(wire_equation U A D L).mpr ?_⟩
    rw [h,full_blocks]
    simp only [A,D,L,Equiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact (ScalarExtension.pack X M G (fun j => (R j)ᵀ)).symm.trans hQ

variable {F : Type} [AddCommGroup F] [Module ℝ F]

theorem response_iff [Nonempty I] (J : Mat I →ₗ[ℝ] F)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1) :
    Visible.wire (response (B := B) J) N m ↔
      possible (Words B N) (power (blockSlices (polar (centering I))) N) m :=
  (cost J h N m).trans (flatten centered _ centered_blocks)

end PLDR.Bridge
