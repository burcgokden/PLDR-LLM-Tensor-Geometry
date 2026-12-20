module

public import Proofs.Panel

/-! A rescaled limit with independent columns suffices. Each finite
rescaling may discard or mix coordinates of the observed response. -/
@[expose] public section
noncomputable section
namespace PLDR.Panel
open Matrix Filter Topology

variable {I J K Θ : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

def volume (X : Matrix J I ℝ) := (Xᵀ * X).det

theorem volume_iff (X : Matrix J I ℝ) :
    volume X ≠ 0 ↔ Function.Injective X.mulVec := by
  rw [volume, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, ← coe_mulVecLin, ← coe_mulVecLin,
    ← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]

theorem analytic_volume (A : Θ → Matrix J I ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => A x i j) θ) (θ : Θ) :
    AnalyticAt ℝ (fun x => volume (A x)) θ := by
  simp only [volume, Matrix.det_apply', Matrix.mul_apply, transpose_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (ha _ _ _).mul (ha _ _ _)

theorem generic_of_limit (A : Θ → Matrix J I ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => A x i j) θ)
    (u : ℕ → Θ) (L : ℕ → Matrix K J ℝ) (V : Matrix K I ℝ)
    (hv : Function.Injective V.mulVec)
    (ht : Tendsto (fun n => L n * A (u n)) atTop (𝓝 V)) :
    IsOpen {x | Function.Injective (A x).mulVec} ∧ Dense {x | Function.Injective (A x).mulVec} := by
  have hc : Continuous (volume : Matrix K I ℝ → ℝ) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
  have hlim := (hc.tendsto V).comp ht
  obtain ⟨n,hn⟩ := (hlim.eventually (isOpen_ne.mem_nhds ((volume_iff V).mpr hv))).exists
  have witness : volume (A (u n)) ≠ 0 := by
    rw [volume_iff]
    intro v w e
    apply (volume_iff (L n * A (u n))).mp hn
    rw [← mulVec_mulVec, ← mulVec_mulVec, e]
  let g (x : Θ) := volume (A x)
  have hg : AnalyticOnNhd ℝ g Set.univ := fun x _ => analytic_volume A ha x
  simp_rw [← volume_iff]
  constructor
  · exact isOpen_ne_fun (show Continuous g from continuous_iff_continuousAt.mpr
      fun x => (hg x (Set.mem_univ _)).continuousAt) continuous_const
  · intro x
    by_contra h
    have he : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      by_contra ne
      exact hy (subset_closure ne)
    exact witness (congrFun (hg.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) (u n))

end PLDR.Panel
