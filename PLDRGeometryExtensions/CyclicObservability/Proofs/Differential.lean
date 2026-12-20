module

public import Proofs.Space

/-! First and mixed differentials for the stacked centered response. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires Filter Topology
open scoped Matrix.Norms.Elementwise
variable {B I F : Type} [Fintype I] [Fintype B] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem gram_zero : HasFDerivAt (fun Z : Matrix B I ℝ => Zᵀ * Z)
    (0 : Matrix B I ℝ →L[ℝ] Mat I) 0 := by
  let V := Matrix B I ℝ
  let A : V →ₗ[ℝ] V →ₗ[ℝ] Mat I := LinearMap.mk₂ ℝ (fun X Y => Xᵀ * Y)
    (by intros; rw [transpose_add,Matrix.add_mul])
    (by intros; rw [transpose_smul,Matrix.smul_mul])
    (by intros; rw [Matrix.mul_add]) (by intros; rw [Matrix.mul_smul])
  let C : V →L[ℝ] V →L[ℝ] Mat I :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp A)
  have h := C.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0 : V))
  simp only [id_eq,map_zero,add_zero] at h
  convert! h using 1

theorem zero_response (f : Mat I → F) (D : Mat I) (h : DifferentiableAt ℝ f D) :
    HasFDerivAt (fun Z : Matrix B I ℝ => f (D + Zᵀ * Z)) (0 : Matrix B I ℝ →L[ℝ] F) 0 := by
  let g := fun Z : Matrix B I ℝ => D + Zᵀ * Z
  have hg : HasFDerivAt g (0 : Matrix B I ℝ →L[ℝ] Mat I) 0 :=
    (gram_zero (B := B) (I := I)).const_add D
  have hh : DifferentiableAt ℝ f (g 0) := by simpa [g] using h
  simpa only [Function.comp_def,g,ContinuousLinearMap.comp_zero] using hh.hasFDerivAt.comp 0 hg

theorem killed (f : Mat I → F) (D U : Mat I) (h : DifferentiableAt ℝ f D)
    (hi : ∀ t : ℝ, f (D+t • U) = f D) : fderiv ℝ f D U = 0 := by
  have hu : HasDerivAt (fun t : ℝ => D+t • U) U 0 := by
    apply HasDerivAt.const_add D
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const U
  have hv : HasFDerivAt f (fderiv ℝ f D) (D+(0:ℝ) • U) := by simpa using h.hasFDerivAt
  have he : HasDerivAt (fun t : ℝ => f (D+t • U)) (fderiv ℝ f D U) 0 :=
    hv.comp_hasDerivAt 0 hu
  rw [funext hi] at he
  exact he.unique (hasDerivAt_const _ _)

theorem mixed [Nonempty I] (f : Mat I → F) (D : Mat I)
    (hd : ∀ᶠ M in 𝓝 D, DifferentiableAt ℝ f M)
    (hc : ContinuousAt (fderiv ℝ f) D)
    (hi : ∀ t : ℝ, f (D+t • average I) = f D)
    (X Y : Matrix B I ℝ) :
    (2:ℝ)⁻¹ • deriv (fun s : ℝ => deriv (fun t : ℝ =>
      let Z := s • X + t • Y
      f (D + Zᵀ * Z)) 0) 0 =
      fderiv ℝ f D (project (Xᵀ * Y)) := by
  have eq (s t : ℝ) :
      D+(s • X + t • Y)ᵀ * (s • X + t • Y) =
      D+s^2 • (Xᵀ * X)+t • (s • (Xᵀ * Y+Yᵀ * X) + t • (Yᵀ * Y)) := by
    simp only [transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,smul_add,smul_smul,pow_two,mul_comm s t]
    abel
  have h := (Response.mixed_quadratic f D (Xᵀ * X) (Xᵀ * Y + Yᵀ * X) (Yᵀ * Y) hd hc).deriv
  simp only [eq,h,project,map_sub]
  obtain ⟨t,ht⟩ := scalar (symPart (Xᵀ * Y))
  rw [ht,map_smul,killed f D _ hd.self_of_nhds hi,smul_zero,sub_zero,
    symPart,transpose_mul,transpose_transpose,map_smul]
  rfl

end PLDR.Visible
