module

public import SliceCore.Sites

/-! Lifting a rectangular certificate to the integer site maps.
The same preimages work over all commutative rings after extraction. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix Finset
variable {I J O T : Type} {d N m : ℕ} {c : Bool}

def IntegralRecovery (d : ℕ) (c : Bool) (N m : ℕ) : Prop :=
  let I := Fin N → Index d
  ∃ (A : Fin m → Matrix I I ℤ) (L : Fin m → Matrix (Fin N → Slot d c) (I × I) ℤ),
    ∀ (R : Type) [CommRing R],
    (∑ j, kronecker ((A j).map (Int.castRingHom R)) (1 : Matrix I I R) *
      (flat (words (block d c) N)).map (Int.castRingHom R) *
        (L j).map (Int.castRingHom R)) = 1

theorem preimages [Fintype I] [DecidableEq I] [Fintype J] [Fintype O]
    {V : Slice O I} (h : Covers V J I) :
    ∃ (A : J → Matrix I I ℤ) (L : J → Matrix O (I × I) ℤ),
      (∑ j, kronecker (A j) (1 : Matrix I I ℤ) * flat V * L j) = 1 := by
  obtain ⟨A,hA⟩ := (covers_iff _).mp h
  obtain ⟨Y,hY⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  refine ⟨fun j => Matrix.of (A j), fun j => Matrix.of fun o a => Y (j,o) a,?_⟩
  ext ⟨x,y⟩ a
  simpa [Matrix.sum_apply,Matrix.mul_apply,flat,Fintype.sum_prod_type,system,
    Matrix.one_apply,mul_ite,ite_mul] using congrArg (fun M => M (x,y) a) hY

theorem Realizes.rings (h : Realizes d c N m) : IntegralRecovery d c N m := by
  obtain ⟨A,L,e⟩ := preimages h
  refine ⟨A,L,fun R _ => ?_⟩
  ext ⟨x,y⟩ a
  have he := congrArg (fun M => (Int.castRingHom R) (M (x,y) a)) e
  simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,Matrix.map_apply,apply_ite,
    Fintype.sum_prod_type] using he

theorem kron_rat_one [DecidableEq I] :
    asRat (1 : Matrix I I ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)

theorem Realizes.sites (h : Realizes d c N m) (T : Type) [Fintype T] [DecidableEq T] :
    SiteRecovery T d c N m := by
  obtain ⟨A,L,e⟩ := h.rings
  obtain ⟨W,M,hw⟩ := word_extract d N c
  let I := Fin N → Index d
  have eq :
      (∑ j, kronecker (asRat (A j * W)) (asRat W) * powerMat (polar d c) N *
        asRat (M * L j)) = (1 : Matrix (I × I) (I × I) ℚ) := by
    have h1 :
        (∑ j, kronecker (asRat (A j)) (1 : Matrix I I ℚ) *
          asRat (flat (words (block d c) N)) * asRat (L j)) = 1 := e ℚ
    rw [← h1,hw]
    apply Finset.sum_congr rfl
    intro j _
    rw [rat_mul,rat_mul]
    have hk : kronecker (asRat (A j) * asRat W) (asRat W) =
        kronecker (asRat (A j)) (1 : Matrix I I ℚ) * kronecker (asRat W) (asRat W) := by
      simpa only [kronecker,Matrix.one_mul] using
        Matrix.mul_kronecker_mul (asRat (A j)) (asRat W) (1 : Matrix I I ℚ) (asRat W)
    rw [hk]
    simp only [Matrix.mul_assoc]
  refine ⟨fun j => kronecker (1 : Matrix T T ℤ) (A j * W),
    kronecker (1 : Matrix T T ℤ) W,fun j => M * L j,?_⟩
  have eT := congrArg (token T) eq
  rw [tok_sum] at eT
  rw [← eT]
  apply Finset.sum_congr rfl
  intro j _
  rw [tok_out,tok_in,rat_kronecker,rat_kronecker,kron_rat_one]

end IntegralSlices
