module

public import Proofs.Projection

/-! The free translation has any prescribed nonnegative squared length
if the centered columns fail to span the token space. -/
@[expose] public section
noncomputable section
namespace PLDRAffine
open Matrix PLDR Finset
variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
theorem orthogonal_translation (X : Matrix S I ℝ) (t : ℝ) (ht : 0 ≤ t)
    (he : X.rank = Fintype.card S → t = 0) :
    ∃ w : S → ℝ, Xᵀ *ᵥ w = 0 ∧ ∑ i, w i * w i = t := by
  by_cases h : X.rank = Fintype.card S
  · exact ⟨0,by simp,by simp [he h]⟩
  have hn : ¬ Function.Injective Xᵀ.mulVecLin := by
    intro hi
    apply h
    rw [← Matrix.rank_transpose,← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj hi,Module.finrank_pi]
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,hab,hne⟩ := hn
  let v := a - b
  have hz : Xᵀ *ᵥ v = 0 := by
    change Xᵀ.mulVecLin (a-b) = 0
    rw [map_sub,hab,sub_self]
  let r := ∑ i, v i * v i
  have hr : 0 < r := by
    have n : r ≠ 0 := fun h0 => hne (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0))
    exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm n)
  let s := Real.sqrt (t/r)
  refine ⟨s • v,by rw [Matrix.mulVec_smul,hz,smul_zero],?_⟩
  have eq : s^2 = t/r := Real.sq_sqrt (by positivity)
  calc
    _ = s^2 * r := by
      unfold r
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]; ring
    _ = t := by rw [eq,div_mul_cancel₀ _ hr.ne']

def shift (w : S → ℝ) : Matrix S I ℝ := Matrix.of fun i _ => w i

omit [Fintype S] in
theorem shift_center (w : S → ℝ) : shift (I := I) w * Wires.centering I = 0 := by
  rw [← centered_right]
  ext i j
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp [shift,rowCenter,center,mean,h]

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem shift_orthogonal (X : Matrix S I ℝ) (w : S → ℝ) (h : Xᵀ *ᵥ w = 0) :
    Xᵀ * shift (I := I) w = 0 := by
  ext i j
  exact congrFun h i

theorem realize_translation (Q : Matrix S I ℝ) (G : Matrix I I ℝ) (hs : Gᵀ = G)
    (h : Penrose (Wires.centering I * Bmat Q) G) (t : ℝ) (ht : 0 ≤ t)
    (he : (Q * Wires.centering I).rank = Fintype.card S → t = 0) :
    ∃ T : Matrix S I ℝ, Bmat T = Bmat Q ∧
      Tᵀ * T = Bmat Q * G * (Bmat Q)ᵀ + Matrix.of (fun _ _ => t) := by
  let X := Q * Wires.centering I
  let Y := X * G * Xᵀ * Q
  obtain ⟨w,hw,hw2⟩ := orthogonal_translation X t ht he
  let W : Matrix S I ℝ := shift w
  have xw : Xᵀ * W = 0 := shift_orthogonal X w hw
  have wx : Wᵀ * X = 0 := by simpa using congrArg Matrix.transpose xw
  have wy : Wᵀ * Y = 0 := by
    unfold Y
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,wx,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
  have yw : Yᵀ * W = 0 := by simpa using congrArg Matrix.transpose wy
  have ww : Wᵀ * W = Matrix.of (fun _ _ => t) := by ext; exact hw2
  have w0 : W * Wires.centering I = 0 := shift_center w
  obtain ⟨h1,h2,h3,_⟩ := basePoint Q G hs h
  change Y * Wires.centering I = X at h1
  change Bmat Y = Bmat Q at h2
  change Yᵀ * Y = _ at h3
  refine ⟨Y+W,?_,?_⟩
  · unfold Bmat at *
    rw [Matrix.mul_assoc,Matrix.add_mul,h1,w0,add_zero,transpose_add,Matrix.add_mul,wx,add_zero]
    rw [Matrix.mul_assoc,h1] at h2
    exact h2
  · rw [transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h3,yw,wy,ww,
      add_zero,zero_add]

end PLDRAffine
