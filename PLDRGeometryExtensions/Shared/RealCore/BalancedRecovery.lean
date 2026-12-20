module

public import RealCore.Coverage
public import RealCore.OneWire

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! A balanced projector gives a spanning family of first-input translates.
The columns of each translated projector come from one block of the recovery
matrix. The block index is local to the first input and the output. -/

noncomputable section
namespace PLDR.Wires
open Matrix Module
open scoped Kronecker InnerProductSpace

namespace Recovery

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Matrix of the orthogonal projection onto a subspace in Euclidean coordinates. -/
def projection (V : Submodule ℝ (EuclideanSpace ℝ A)) : Matrix A A ℝ :=
  toEuclideanLin.symm (V.subtypeL.comp V.orthogonalProjectionOnto).toLinearMap

theorem as_map (V : Submodule ℝ (EuclideanSpace ℝ A)) :
    toEuclideanLin (projection V) =
      (V.subtypeL.comp V.orthogonalProjectionOnto).toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

theorem projection_trace (V : Submodule ℝ (EuclideanSpace ℝ A)) :
    (projection V).trace = (finrank ℝ V : ℝ) := by
  have isProj : LinearMap.IsProj V (toEuclideanLin (projection V)) := by
    rw [as_map]
    exact ⟨fun x => (V.orthogonalProjectionOnto x).property,
      fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have ht := isProj.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun A ℝ).toBasis,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] at ht
  exact ht

theorem symmetric (V : Submodule ℝ (EuclideanSpace ℝ A)) :
    (projection V)ᵀ = projection V := by
  apply toEuclideanLin.injective
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint, as_map]
  exact (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp V.starProjection_isSymmetric

theorem compose (M N : Matrix A A ℝ) :
    toEuclideanLin (M * N) = (toEuclideanLin M).comp (toEuclideanLin N) := by
  rw [toEuclideanLin_eq_toLin_orthonormal, toLin_mul _ (EuclideanSpace.basisFun A ℝ).toBasis]

variable {U V : Submodule ℝ (EuclideanSpace ℝ A)}

theorem absorb (h : U ≤ V) : projection V * projection U = projection U := by
  apply toEuclideanLin.injective
  rw [compose, as_map, as_map]
  apply LinearMap.ext
  intro x
  exact Submodule.starProjection_eq_self_iff.mpr (h (U.orthogonalProjectionOnto x).property)

/-- The increment is itself an orthogonal projection. -/
theorem difference (h : U ≤ V) :
    let D := projection V - projection U
    Dᵀ = D ∧ D * D = D := by
  have right : projection U * projection V = projection U := by
    simpa only [transpose_mul, symmetric] using congrArg Matrix.transpose (absorb h)
  constructor
  · rw [transpose_sub, symmetric, symmetric]
  · rw [sub_mul, mul_sub, mul_sub, absorb le_rfl, absorb h, right, absorb le_rfl, sub_self,
        sub_zero]

theorem projects_to_zero (M : Matrix A A ℝ) (h : LinearMap.range (toEuclideanLin M) ≤ U) :
    projection Uᗮ * M = 0 := by
  apply toEuclideanLin.injective
  rw [compose, as_map, map_zero]
  apply LinearMap.ext
  intro x
  have hx : toEuclideanLin M x ∈ U := h (LinearMap.mem_range_self _ _)
  have zero := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hx
  exact congrArg Uᗮ.subtype zero

end Recovery

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The join uses membership in the list. Repeated choices do not enlarge the span. -/
def translateSpan (T : PairMatrix I) (s : List (Signed I)) :
    Submodule ℝ (EuclideanSpace ℝ (I × I)) :=
  ⨆ g ∈ s, LinearMap.range (toEuclideanLin (translateFirst T g))

/-- An explicit number of signed translates spans the full feature space.
The integer deficit and its orthogonal projector are constructed here. -/
theorem full_span [Nonempty I] {T : PairMatrix I} {p : ℝ}
    (pos : 0 < p) (bound : p ≤ 1) (bal : Balanced T p) (sym : Tᵀ = T) (idem : T * T = T) :
    ∃ s : List (Signed I), s.length = ⌈(1 + Real.log (Fintype.card (I × I))) / p⌉₊ ∧
      translateSpan T s = ⊤ := by
  let gap (s : List (Signed I)) := (translateSpan T s)ᗮ
  have initial : finrank ℝ (gap []) = Fintype.card (I × I) := by
    have empty : translateSpan T [] = ⊥ :=
      bot_unique (iSup₂_le fun _ h => False.elim (List.not_mem_nil h))
    have filled : gap [] = ⊤ := (Submodule.orthogonal_eq_top_iff _).mpr empty
    rw [filled, finrank_top, finrank_euclideanSpace]
  have smaller (s : List (Signed I)) (g : Signed I) : gap (g :: s) ≤ gap s := by
    apply Submodule.orthogonal_le
    exact iSup₂_le fun k hk => le_iSup₂_of_le k (List.mem_cons_of_mem _ hk) le_rfl
  have chosen (s : List (Signed I)) (g : Signed I) :
      LinearMap.range (toEuclideanLin (translateFirst T g)) ≤ translateSpan T (g :: s) :=
    le_iSup₂_of_le g List.mem_cons_self le_rfl
  obtain ⟨s, hlen, hzero⟩ := coverage pos bound bal sym idem
    (fun s => Recovery.projection (gap s)) (fun s => finrank ℝ (gap s))
    (by
      rw [initial]
      exact Fintype.card_pos)
    (fun s => Recovery.projection_trace (gap s))
    (fun s g => Recovery.difference (smaller s g))
    (fun s g => Recovery.projects_to_zero _ (chosen s g))
  refine ⟨s, by rwa [initial] at hlen, ?_⟩
  exact Submodule.orthogonal_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp hzero)

/-- A signed permutation in the convention used by translateFirst. -/
def firstAction (g : Signed I) : Mat I :=
  Matrix.of fun i j => if j = g.1 i then polarity (g.2 i) else 0

namespace Recovery

theorem conjugate (T : PairMatrix I) (g : Signed I) :
    translateFirst T g =
      (firstAction g ⊗ₖ (1 : Mat I)) * T * (firstAction g ⊗ₖ (1 : Mat I))ᵀ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [translateFirst, Matrix.mul_apply, Fintype.sum_prod_type, firstAction,
    Matrix.one_apply, ite_mul, mul_ite]
  ring

variable {J O : Type} [Fintype J] [Fintype O] [DecidableEq J] [DecidableEq O]

omit [DecidableEq I] [DecidableEq J] [DecidableEq O] in
/-- Inclusion of a block's columns gives inclusion of its entire image. -/
theorem block_le (X : Matrix (I × I) O ℝ) (A : J → Mat I) (B : Mat I) (j : J) :
    LinearMap.range ((A j ⊗ₖ B) * X).mulVecLin ≤
      LinearMap.range (translatedSlices X A B).mulVecLin := by
  rw [range_mulVecLin, range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨o, rfl⟩
  exact ⟨(j,o), rfl⟩

theorem range_le {M : PairMatrix I} {Y : Matrix (I × I) (J × O) ℝ}
    (h : LinearMap.range M.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    LinearMap.range (toEuclideanLin M) ≤ LinearMap.range (toEuclideanLin Y) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := h (LinearMap.mem_range_self M.mulVecLin (WithLp.equiv 2 _ v))
  refine ⟨(WithLp.equiv 2 _).symm w, ?_⟩
  exact congrArg (WithLp.equiv 2 _).symm hw

end Recovery

/-- Given a balanced projector factoring through the transformed slices, one
selector of the stated size suffices. B acts identically at every selector
value. The token factor is suppressed on both sides of the equation. -/
theorem balanced_recovery [Nonempty I] {O : Type} [Fintype O] [DecidableEq O]
    {T : PairMatrix I} {p : ℝ}
    (pos : 0 < p) (bound : p ≤ 1) (bal : Balanced T p) (sym : Tᵀ = T) (idem : T * T = T)
    (X : Matrix (I × I) O ℝ) (B : Mat I) (R : Matrix O (I × I) ℝ)
    (factor : T = ((1 : Mat I) ⊗ₖ B) * X * R) :
    ∃ s : List (Signed I), s.length = ⌈(1 + Real.log (Fintype.card (I × I))) / p⌉₊ ∧
      ∃ L : Matrix (I × I) (Fin s.length × O) ℝ,
        (selectFirst (firstAction ∘ s.get) ⊗ₖ B) * attachWire (Fin s.length) X * Lᵀ =
          blockSlices (full I) := by
  obtain ⟨s, len, span⟩ := full_span pos bound bal sym idem
  refine ⟨s, len, ?_⟩
  let A := firstAction ∘ s.get
  let Y := translatedSlices X A B
  have covered : translateSpan T s ≤ LinearMap.range (toEuclideanLin Y) := by
    refine iSup₂_le fun g hg => Recovery.range_le ?_
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
    have fac : translateFirst T (s.get j) =
        ((A j ⊗ₖ B) * X) * (R * (A j ⊗ₖ (1 : Mat I))ᵀ) := by
      rw [Recovery.conjugate, factor]
      simp only [A, Function.comp_apply, ← Matrix.mul_assoc, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    rw [fac, mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans (Recovery.block_le X A B j)
  have onto := top_unique (span ▸ covered : ⊤ ≤ LinearMap.range (toEuclideanLin Y))
  apply recover_product
  change Y.rank = _
  rw [toEuclideanLin_eq_toLin_orthonormal] at onto
  rw [rank_eq_finrank_range_toLin Y (EuclideanSpace.basisFun _ ℝ).toBasis
    (EuclideanSpace.basisFun _ ℝ).toBasis, onto, finrank_top, finrank_euclideanSpace]

end PLDR.Wires
