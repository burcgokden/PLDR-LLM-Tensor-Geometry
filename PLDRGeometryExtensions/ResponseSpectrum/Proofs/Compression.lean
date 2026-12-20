module
public import Proofs.Products

@[expose] public section
noncomputable section
namespace PLGACompression
open Matrix Finset Filter Topology

variable {T D V I : Type} [Fintype T] [Fintype D] [Fintype V] [Fintype I]
  [DecidableEq T] [DecidableEq D] [DecidableEq V] [DecidableEq I]

/-- Matrix of M ↦ sym M - ⟪M,E⟫ E with E the all-ones matrix divided by d. -/
def projector (D : Type) [Fintype D] [DecidableEq D] :
    Matrix (D × D) (D × D) ℝ :=
  Matrix.of fun (i,j) (x,y) =>
    ((if (i,j) = (x,y) then 1 else 0) + (if (j,i) = (x,y) then 1 else 0)) / (1+1) -
      1 / (Fintype.card D : ℝ)^2

/-- Columns are Frobenius orthonormal coordinates for the centered symmetric subspace. -/
def Centered (P : Matrix (D × D) V ℝ) :=
  Pᵀ * P = 1 ∧ P * Pᵀ = projector D

def contraction (T : Type) [DecidableEq T] (P : Matrix (D × D) V ℝ) :
    Matrix ((T × D) × (T × D)) V ℝ :=
  Matrix.of fun ((t,x),(u,y)) v => if t = u then P (x,y) v else 0

/-- Coefficients of J Π(XᵀY) with outputs indexing columns, using a common logit scale. -/
def response (T : Type) [DecidableEq T] (P : Matrix (D × D) V ℝ)
    (J : Matrix I V ℝ) := contraction T P * Jᵀ

variable {P : Matrix (D × D) V ℝ} {J : Matrix I V ℝ}

omit [DecidableEq I] [Fintype I] in
theorem covariance (T : Type) [Fintype T] [DecidableEq T]
    (hP : Centered P) (J : Matrix I V ℝ) :
    (response T P J)ᵀ * response T P J = (Fintype.card T : ℝ) • (J*Jᵀ) := by
  have hc : (contraction T P)ᵀ * contraction T P = (Fintype.card T : ℝ) • (Pᵀ * P) := by
    ext i j
    simp [Matrix.mul_apply,contraction,Fintype.sum_prod_type,ite_mul,mul_ite]
  rw [response,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (contraction T P),hc,hP.1,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]

omit [DecidableEq I] in
lemma response_mass (T : Type) [Fintype T] [DecidableEq T]
    (hP : Centered P) (J : Matrix I V ℝ) :
    mass (response T P J) = (Fintype.card T : ℝ) * mass J := by
  rw [mass_trace,covariance T hP,trace_smul,trace_mul_comm,mass_trace,smul_eq_mul]

omit [DecidableEq I] in
theorem direction (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (hP : Centered P) (hJ : 0 < mass J)
    (W : Matrix V (Fin 1) ℝ) (hw : Wᵀ * W = 1) :
    mass (response T P J - response T P (J * W * Wᵀ)) / mass (response T P J) =
      1 - mass (J * W) / mass J := by
  have hs : mass (J - J * W * Wᵀ) = mass J - mass (J * W) := by
    let B := J * W
    have h1 : (Jᵀ * (B * Wᵀ)).trace = (Bᵀ * B).trace := by
      rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
      simp [B]
    have h2 : ((B * Wᵀ)ᵀ * J).trace = (Bᵀ * B).trace := by
      rw [← trace_transpose,transpose_mul,transpose_transpose,h1]
    have h3 : ((B * Wᵀ)ᵀ * (B * Wᵀ)).trace = (Bᵀ * B).trace := by
      rw [trace_mul_comm,transpose_mul,transpose_transpose,Matrix.mul_assoc B,← Matrix.mul_assoc Wᵀ,
        hw,Matrix.one_mul,trace_mul_comm]
    rw [mass_trace,mass_trace,mass_trace,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      trace_sub,trace_sub,trace_sub,h1,h2,h3]
    ring
  rw [show response T P J - response T P (J * W * Wᵀ) =
      response T P (J-J * W * Wᵀ) by simp [response,Matrix.mul_sub],
    response_mass T hP,response_mass T hP,hs,mul_div_mul_left _ _ (by positivity),
    sub_div,div_self hJ.ne']

theorem spectrum_and_rate (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (hP : Centered P) (hJ : 0 < mass J) :
    ∃ (U : Matrix I I ℝ) (v : I → ℝ) (p : Source I),
      Spectrum Jᵀ U v ∧
      Spectrum (response T P J) U (fun i => Fintype.card T * v i) ∧
      (∀ i, p.p i = v i / mass J) ∧
      (∀ b, Optimizes (response T P J) p.p b) ∧
      (∀ n b, Optimizes (copies (response T P J) n) p.prob b) ∧
      Codes (response T P J) p.entropy := by
  obtain ⟨U,v,h1,h2,h3,_⟩ := diag_basis Jᵀ
  have hv : Spectrum Jᵀ U v := ⟨h1,h2,h3⟩
  have h : Spectrum (response T P J) U (fun i => Fintype.card T * v i) := by
    refine ⟨h1,h2,?_⟩
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (response T P J)ᵀ,
      covariance T hP,Matrix.smul_mul,Matrix.mul_smul]
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc J] at h3
    rw [h3]
    ext i j; by_cases he : i = j <;> simp [he]
  have hm : 0 < mass (response T P J) := by rw [response_mass T hP]; positivity
  refine ⟨U,v,law h hm,hv,h,?_,bottleneck h hm,h.atPower hm,h.coding hm⟩
  intro i
  simp only [law,response_mass T hP]
  rw [mul_div_mul_left _ _ (by positivity)]

omit [DecidableEq I] [DecidableEq D] [DecidableEq V] [Fintype I] in
theorem evaluate (P : Matrix (D × D) V ℝ) (J : Matrix I V ℝ) (X Y : Matrix T D ℝ) (i : I) :
    (∑ z : ((T × D) × (T × D)), X z.1.1 z.1.2 * Y z.2.1 z.2.2 * response T P J z i) =
      ∑ v, J i v * ∑ a, (Xᵀ * Y) a.1 a.2 * P a v := by
  unfold response
  simp only [Matrix.mul_apply,transpose_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [contraction,Matrix.of_apply,Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_mul,mul_sum]
  conv_rhs =>
    arg 2; ext x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  apply sum_congr rfl
  intro y _
  ring

end PLGACompression
