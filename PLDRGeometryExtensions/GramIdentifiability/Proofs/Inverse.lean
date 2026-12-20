module

public import Proofs.Residual

/-! A symmetric Moore-Penrose inverse and the orthogonal projection
used in the proof of the fixed-length corollary. -/
@[expose] public section
noncomputable section
namespace PLDRAffine
open Matrix
variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]

def Penrose (K G : Matrix I I ℝ) : Prop :=
  K * G * K = K ∧ G * K * G = G ∧ (K * G)ᵀ = K * G ∧ (G * K)ᵀ = G * K

theorem symmetricInverse (K : Matrix I I ℝ) (h : Kᵀ = K) :
    ∃ G : Matrix I I ℝ, Gᵀ = G ∧ Penrose K G := by
  have hK : K.IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,h]
  let U := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) hK.eigenvectorUnitary
  let d := RCLike.ofReal (K := ℝ) ∘ hK.eigenvalues
  have e : K = U (diagonal d) := hK.spectral_theorem
  let v := fun i => (d i)⁻¹
  have sym (a : I → ℝ) : (U (diagonal a))ᵀ = U (diagonal a) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    change star (U (diagonal a)) = _
    rw [← map_star]
    simp [Matrix.star_eq_conjTranspose]
  refine ⟨U (diagonal v),sym _,?_⟩
  unfold Penrose
  rw [e,← map_mul,← map_mul,← map_mul,← map_mul]
  simp only [diagonal_mul_diagonal,sym]
  constructor
  · congr 2
    funext i
    simp [v]
  · refine ⟨?_,trivial,trivial⟩
    congr 2
    funext i
    by_cases hi : d i = 0
    · simp [v,hi]
    · simp [v,hi]

omit [DecidableEq I] in
theorem projection (X : Matrix S I ℝ) (G : Matrix I I ℝ)
    (hs : Gᵀ = G) (hg : Penrose (Xᵀ * X) G) :
    let P := X * G * Xᵀ
    Pᵀ = P ∧ P * P = P ∧ P * X = X := by
  intro P
  have hp : Pᵀ = P := by simp only [P,transpose_mul,transpose_transpose,hs,Matrix.mul_assoc]
  have eq : Xᵀ * (P * X) = Xᵀ * X := by
    simpa only [P, Matrix.mul_assoc] using hg.1
  have pe : P * (P * X) = P * X := by
    unfold P at *
    rw [Matrix.mul_assoc (X*G),eq,← Matrix.mul_assoc]
  have hx : P * X = X := by
    apply sub_eq_zero.mp
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_eq_transpose_of_trivial,transpose_sub,transpose_mul,hp,
      Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_sub P,pe,sub_self,Matrix.mul_zero,
      Matrix.mul_sub,eq,sub_self,sub_self]
  refine ⟨hp,?_,hx⟩
  calc
    P * P = P * (X * G * Xᵀ) := rfl
    _ = P := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx]

end PLDRAffine
