module

public import PLDRGeometry.Polar
public import PLDRGeometry.Identities

@[expose] public section

/-! Contraction of the coefficient arrays from §6 with the actual inputs.
The normal and centered projectors are both instantiated. -/
noncomputable section
open Finset Matrix
namespace PLDR.Wires
variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S]

def evaluate (B : Block I I) (X Y : Matrix S I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ t, ∑ a, ∑ b, X t a * Y t b * B a i j b

theorem contract (P : Matrix I I ℝ) (X Y : Matrix S I ℝ) :
    evaluate (wire P) X Y = Xᵀ * Y * Pᵀ := by
  have he (a i j b : I) : wire P a i j b = if i = a then P j b else 0 := by
    by_cases h : i = a <;> simp [wire,h]
  ext i j
  simp only [evaluate,Matrix.of_apply,he,mul_ite,mul_zero,← ite_sum_zero,
    sum_ite_eq,mem_univ,ite_true,Matrix.mul_apply,transpose_apply,sum_mul]
  rw [sum_comm]

theorem contract_swap (P : Matrix I I ℝ) (X Y : Matrix S I ℝ) :
    evaluate (swapped P) X Y = Yᵀ * X * Pᵀ := by
  ext i j
  simp only [evaluate,Matrix.of_apply,swapped,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,ite_true,Matrix.mul_apply,transpose_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem polar_gram (P : Matrix I I ℝ) (hp : Pᵀ = P) (Q : Matrix S I ℝ) :
    evaluate (mid (wire P) (swapped P)) Q Q = Matrix.of (gram Q) * P := by
  have ha : evaluate (mid (wire P) (swapped P)) Q Q =
      Matrix.of fun i j => (evaluate (wire P) Q Q i j + evaluate (swapped P) Q Q i j) / 2 := by
    ext i j
    simp only [evaluate,Matrix.of_apply,mid,mul_div_assoc',mul_add,sum_add_distrib, ← sum_div]
  rw [ha,contract,contract_swap,gram_matrix,conjTranspose_eq_transpose_of_trivial,hp]
  ext i j
  simp only [Matrix.of_apply]; ring

theorem centered_contraction (Q : Matrix S I ℝ) :
    evaluate (mid (wire (centering I)) (swapped (centering I))) Q Q =
      Matrix.of (rowCenter (gram Q)) := by
  have hp : (centering I)ᵀ = centering I := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact centering_star
  rw [polar_gram _ hp]
  exact (centered_right (Matrix.of (gram Q))).symm

section
variable [Fintype K] [DecidableEq K] [Nonempty K]

theorem centered_price (s l12 l13 l23 : ℝ)
    (p : Prices (Option K) (l12 * bits s + l13 * bits (Fintype.card (Option K))) l23) :
    p.H (Option K) (wire (centering (Option K))) =
      l12 * bits s + l13 * bits (Fintype.card (Option K)) + l23 * bits (Fintype.card K) := by
  have h := gram_price s l12 l13 l23 p (frame K) (frame_orthogonal K)
  rwa [frame_projection] at h

theorem centered_polar {s : ℝ} (hs : 0 < s)
    (p : Equilateral (Option K) (bits s + bits (Fintype.card (Option K)))) :
    let d : ℝ := Fintype.card (Option K)
    let w := bits (s*d*Fintype.card K)
    let Z := mid (wire (centering (Option K))) (swapped (centering (Option K)))
    w - 3/2 * bits (2*d/(d+1)) ≤ p.H (Option K) Z ∧ p.H (Option K) Z ≤ w + 3/2 := by
  have h := polar_bounds hs p (frame K) (frame_orthogonal K)
  rwa [frame_projection] at h

theorem identity_polar {s : ℝ} (hs : 0 < s)
    (p : Equilateral K (bits s + bits (Fintype.card K))) :
    let d : ℝ := Fintype.card K
    let w := bits (s*d*d)
    let Z := mid (wire (1 : Matrix K K ℝ)) (swapped 1)
    w - 3/2 * bits (2*d/(d+1)) ≤ p.H K Z ∧ p.H K Z ≤ w + 3/2 := by
  have h := polar_bounds hs p (1 : Matrix K K ℝ) (by simp)
  simpa only [Matrix.transpose_one,Matrix.one_mul] using h

end
end PLDR.Wires
