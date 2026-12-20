module

public import PLDRGeometry.Identities

@[expose] public section

/-! Fixed token count in Corollary 3.3. Right centering and the Gram offset
equivalence reduce the question to rigidity of two factors of the same shape. -/
noncomputable section
open Matrix Finset
namespace PLDR

variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [Nonempty I]

/-- A right inverse on the centered columns turns the second factor into
a square isometry. No positivity or arbitrary PSD factorization lemma is needed. -/
theorem gram_eq_of_centered_full_rank (Q T : Matrix S I ℝ) (h : Offset (gram Q) (gram T))
    (hr : (Q * Wires.centering I).rank = Fintype.card S) : gram Q = gram T := by
  classical
  let C := Wires.centering I
  have ht : LinearMap.range (Q * C).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Matrix.finrank_range_mulVecLin]; exact hr)
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective (Q * C).mulVec from (LinearMap.range_eq_top.mp ht))
  let Z := C * R
  have hz : Q * Z = 1 := by rw [← Matrix.mul_assoc]; exact hR
  have hc : Matrix.of (rowCenter (gram Q)) = Matrix.of (rowCenter (gram T)) := by
    obtain ⟨c, hc⟩ := h
    exact congrArg Matrix.of (funext fun i => (center_eq_iff _ _).mpr ⟨c, hc i⟩)
  change Matrix.of (rowCenter (Matrix.of (gram Q))) =
    Matrix.of (rowCenter (Matrix.of (gram T))) at hc
  rw [centered_right, centered_right, gram_matrix, gram_matrix,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial] at hc
  let O := T * Z
  have ho : Qᵀ = Tᵀ * O := by
    have hh := congrArg (fun M : Matrix I I ℝ => M * R) hc
    simp only [Matrix.mul_assoc] at hh
    change Qᵀ * (Q * Z) = Tᵀ * O at hh
    rwa [hz, Matrix.mul_one] at hh
  have hO : Oᵀ * O = 1 := by
    change (T * Z)ᵀ * O = 1
    rw [transpose_mul, Matrix.mul_assoc, ← ho, ← transpose_mul, hz, transpose_one]
  have hq : Q = Oᵀ * T := by
    rw [← transpose_transpose Q, ho, transpose_mul, transpose_transpose]
  apply Matrix.of.injective
  rw [gram_matrix, gram_matrix, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, ho]
  conv_lhs => rhs; rw [hq]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc O, mul_eq_one_comm.mp hO, Matrix.one_mul]

omit [DecidableEq I] [Fintype I] in
/-- Under uniqueness, translating every column by a vector with constant
inner product against the columns must leave the Gram unchanged. -/
theorem translation_offset_zero (Q : Matrix S I ℝ) (w : S → ℝ) {a : ℝ}
    (ha : ∀ i, ∑ t, w t * Q t i = a)
    (uniq : ∀ T : Matrix S I ℝ, Offset (gram Q) (gram T) → gram Q = gram T) :
    2 * a + w ⬝ᵥ w = 0 := by
  let T : Matrix S I ℝ := Matrix.of fun t i => Q t i + w t
  have off (i j : I) : gram T i j = gram Q i j + (2 * a + w ⬝ᵥ w) := by
    simp only [gram, T, of_apply, add_mul, mul_add, sum_add_distrib, dotProduct]
    simp_rw [mul_comm (Q _ i) (w _)]
    rw [ha i, ha j]
    ring
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := off i i
  rw [← uniq T ⟨_, off⟩] at h
  linarith

/-- A normalized Gram determines the Gram among all queries with the same
token type precisely when the centered query has full row rank. -/
theorem fixed_length (Q : Matrix S I ℝ) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    (∀ T : Matrix S I ℝ, normalized ε γ β (gram Q) = normalized ε γ β (gram T) →
      gram Q = gram T) ↔ (Q * Wires.centering I).rank = Fintype.card S := by
  have fiber (T : Matrix S I ℝ) : normalized ε γ β (gram Q) = normalized ε γ β (gram T) ↔
      Offset (gram Q) (gram T) := (gram_fiber_one_zero he hg β Q T).1
  simp_rw [fiber]
  refine ⟨?_, fun h T off => gram_eq_of_centered_full_rank Q T off h⟩
  intro uniq
  let A := Q * Wires.centering I
  have inj : Function.Injective Aᵀ.mulVecLin := by
    intro x y hxy
    let w := x - y
    have hw : Aᵀ.mulVecLin w = 0 := by rw [map_sub, hxy, sub_self]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hw
    let a := ∑ t, w t * mean (Q t)
    have ha (i : I) : ∑ t, w t * Q t i = a := by
      have h := congrFun hw i
      change (∑ t, w t * (Q * Wires.centering I) t i) = 0 at h
      rw [← centered_right] at h
      simp only [of_apply, rowCenter, center, mul_sub, sum_sub_distrib] at h
      exact sub_eq_zero.mp h
    -- Opposite translations cancel the linear part of the offset.
    have h₁ := translation_offset_zero Q w ha uniq
    have hb (i : I) : ∑ t, (-w) t * Q t i = -a := by
      simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, ha]
    have h₂ := translation_offset_zero Q (-w) hb uniq
    rw [neg_dotProduct, dotProduct_neg, neg_neg] at h₂
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (show w ⬝ᵥ w = 0 by linarith))
  change A.rank = _
  rw [← Matrix.rank_transpose A, ← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj inj, Module.finrank_pi]

end PLDR
