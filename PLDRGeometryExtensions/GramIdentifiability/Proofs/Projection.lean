module

public import Proofs.Inverse

/-! Projected queries and translations in the orthogonal complement. -/
@[expose] public section
noncomputable section
namespace PLDRAffine
open Matrix PLDR Finset
variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [Nonempty I]

def Bmat (Q : Matrix S I ℝ) := Qᵀ * Q * Wires.centering I

theorem sameB (Q T : Matrix S I ℝ) {ε : ℝ} (he : 0 < ε)
    {γ : I → ℝ} (hg : AtMostOneZero γ) (β : I → ℝ) :
    normalized ε γ β (PLDR.gram Q) = normalized ε γ β (PLDR.gram T) ↔
      Bmat Q = Bmat T := by
  rw [(gram_fiber_one_zero he hg β Q T).1]
  unfold Bmat
  rw [← conjTranspose_eq_transpose_of_trivial Q,← conjTranspose_eq_transpose_of_trivial T,
    ← gram_matrix,← gram_matrix,← centered_right,← centered_right]
  constructor
  · rintro ⟨c,hc⟩
    ext i j
    simp only [of_apply,rowCenter,center,mean,hc,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · intro h
    have hn : normalized ε γ β (PLDR.gram Q) = normalized ε γ β (PLDR.gram T) := by
      funext i j
      have h1 : center (PLDR.gram Q i) = center (PLDR.gram T i) := congrArg (fun M => M i) h
      simp only [normalized, PLDR.normalize,h1]
    exact (gram_fiber_one_zero he hg β Q T).1.mp hn

omit [Nonempty I] in
theorem Kmat (Q : Matrix S I ℝ) :
    Wires.centering I * Bmat Q = (Q * Wires.centering I)ᵀ * (Q * Wires.centering I) := by
  have hc : (Wires.centering I)ᵀ = Wires.centering I := by
    ext i j
    simp [Wires.centering,eq_comm]
  simp only [Bmat,transpose_mul,hc,Matrix.mul_assoc]

omit [Nonempty I] in
theorem basePoint (Q : Matrix S I ℝ) (G : Matrix I I ℝ) (hs : Gᵀ = G)
    (h : Penrose (Wires.centering I * Bmat Q) G) :
    let X := Q * Wires.centering I
    let P := X * G * Xᵀ
    let Y := P * Q
    Y * Wires.centering I = X ∧ Bmat Y = Bmat Q ∧
      Yᵀ * Y = Bmat Q * G * (Bmat Q)ᵀ ∧ (Q-Y)ᵀ * (Q-Y) = Qᵀ * Q - Yᵀ * Y := by
  intro X P Y
  rw [Kmat] at h
  obtain ⟨hp,hi,hx⟩ := projection X G hs h
  change Pᵀ = P at hp
  change P * P = P at hi
  change P * X = X at hx
  have yx : Y * Wires.centering I = X := by rw [show Y = P * Q from rfl,Matrix.mul_assoc]; exact hx
  have e : Bmat Y = Bmat Q := by
    unfold Bmat
    rw [Matrix.mul_assoc,yx,Matrix.mul_assoc]
    change (P * Q)ᵀ * X = Qᵀ * X
    rw [transpose_mul,hp,Matrix.mul_assoc,hx]
  have ye : Yᵀ * Y = Qᵀ * P * Q := by
    unfold Y
    rw [transpose_mul,hp,← Matrix.mul_assoc,Matrix.mul_assoc Qᵀ,hi]
  refine ⟨yx,e,?_,?_⟩
  · rw [ye,show Bmat Q = Qᵀ * X from Matrix.mul_assoc _ _ _,transpose_mul,transpose_transpose]
    simp only [P,Matrix.mul_assoc]
  · rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      show Qᵀ * Y = Yᵀ * Y from (Matrix.mul_assoc _ _ _).symm.trans ye.symm,
      show Yᵀ * Q = Yᵀ * Y by rw [ye]; unfold Y; rw [transpose_mul,hp],
      sub_self,sub_zero]

end PLDRAffine
