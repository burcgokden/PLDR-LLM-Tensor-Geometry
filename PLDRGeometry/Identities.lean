module

public import PLDRGeometry.Transfer
public import PLDRGeometry.Center

@[expose] public section

/-! From the coordinate model to the matrix and singular-value notation of §5. -/
noncomputable section
open Matrix Finset
namespace PLDR
variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem gram_matrix (Q : Matrix S I ℝ) :
    Matrix.of (gram Q) = Qᴴ * Q := by
  ext i j
  simp [Matrix.mul_apply,gram]

omit [Fintype S] in
theorem centered_right (X : Matrix S I ℝ) :
    Matrix.of (rowCenter X) = X * Wires.centering I := by
  ext i j
  simp [rowCenter,center,mean,Matrix.mul_apply,Wires.centering,mul_sub,mul_ite,
    sum_sub_distrib,div_eq_mul_inv,← sum_mul]

omit [Fintype S] in
theorem centered_left (X : Matrix I S ℝ) :
    Matrix.of (centerRows X) = Wires.centering I * X := by
  ext i j
  simp [centerRows,center,mean,Matrix.mul_apply,Wires.centering,sub_mul,ite_mul,
    sum_sub_distrib,div_eq_mul_inv,← mul_sum]
  ring

theorem centering_star :
    (Wires.centering I)ᴴ = Wires.centering I := by
  ext i j
  simp [Wires.centering,eq_comm]

theorem centered_gram (Q : Matrix S I ℝ) :
    Matrix.of (centerRows (rowCenter (gram Q))) =
      (Q * Wires.centering I)ᴴ * (Q * Wires.centering I) := by
  change Matrix.of (centerRows (Matrix.of (rowCenter (Matrix.of (gram Q))))) = _
  rw [centered_left, centered_right,gram_matrix,conjTranspose_mul, centering_star]
  simp only [Matrix.mul_assoc]

/-- Singular values with zero padding up to the number of columns. -/
def sv (Q : Matrix S I ℝ) (i : I) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Q).eigenvalues i)

omit [DecidableEq I] in
theorem frob_trace (X : Matrix S I ℝ) : frobSq X = (X * Xᴴ).trace := by
  simp [frobSq,sq,Matrix.trace,Matrix.mul_apply,pow_two]

theorem sv_trace (Q : Matrix S I ℝ) :
    frobSq Q = ∑ i, sv Q i ^ 2 := by
  let h := Matrix.isHermitian_conjTranspose_mul_self Q
  let U : Matrix I I ℝ := h.eigenvectorUnitary
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hs : Qᴴ * Q = U * diagonal (RCLike.ofReal ∘ h.eigenvalues) * star U := h.spectral_theorem
  rw [frob_trace, Matrix.trace_mul_comm, hs, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu,
    Matrix.one_mul, trace_diagonal]
  exact sum_congr rfl fun i _ => (Real.sq_sqrt
    (Matrix.eigenvalues_conjTranspose_mul_self_nonneg Q i)).symm

theorem sv_fourth (Q : Matrix S I ℝ) :
    frobSq (Qᴴ * Q) = ∑ i, sv Q i ^ 4 := by
  let h := Matrix.isHermitian_conjTranspose_mul_self Q
  let U : Matrix I I ℝ := h.eigenvectorUnitary
  let D : Matrix I I ℝ := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hs : Qᴴ * Q = U * D * star U := h.spectral_theorem
  rw [frob_trace, h.eq, hs]
  have e : U * D * star U * (U * D * star U) = U * (D * D) * star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U,hu,Matrix.one_mul]
  rw [e,Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  unfold D
  rw [diagonal_mul_diagonal,trace_diagonal]
  apply sum_congr rfl
  intro i _
  change _ = Real.sqrt _ ^ 4
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt
    (Matrix.eigenvalues_conjTranspose_mul_self_nonneg Q i)]
  rw [pow_two]
  rfl

theorem centered_fourth (Q : Matrix S I ℝ) :
    energy (rowCenter (gram Q)) = ∑ i, sv (Q * Wires.centering I) i ^ 4 := by
  change frobSq (Matrix.of (centerRows (rowCenter (gram Q)))) = _
  rw [centered_gram,sv_fourth]

end PLDR
