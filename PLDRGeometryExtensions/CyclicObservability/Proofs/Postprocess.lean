module

public import Proofs.Suffix

/-! Analytic visibility after a convergent family of postprocessings.
The factorization of a concrete logit Jacobian is an explicit hypothesis. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric
open Matrix Wires Filter Topology Panel
open scoped Matrix.Norms.Elementwise

variable {W K J H Θ : Type} [Fintype W] [Fintype K] [Fintype J] [Fintype H] [DecidableEq W]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

theorem generic_output (A : Θ → Matrix J W ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => A x i j) θ)
    (Y : ℕ → Matrix K W ℝ) (M : Matrix K W ℝ)
    (hy : Tendsto Y atTop (𝓝 M)) (hm : Function.Injective M.mulVec)
    (u : ℕ → Θ) (L : ℕ → Matrix H J ℝ) (B : ℕ → Matrix H K ℝ) (P : Matrix H K ℝ)
    (hb : Tendsto B atTop (𝓝 P)) (hp : Function.Injective P.mulVec)
    (hf : ∀ᶠ n in atTop, L n * A (u n) = B n * Y n) :
    IsOpen {θ | Function.Injective (A θ).mulVec} ∧ Dense {θ | Function.Injective (A θ).mulVec} := by
  refine generic_of_limit A ha u L (P*M) ?_ ?_
  · intro z w h
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    exact hm (hp h)
  · have h : Continuous (fun x : Matrix H K ℝ × Matrix K W ℝ => x.1 * x.2) :=
      continuous_fst.matrix_mul continuous_snd
    exact ((h.tendsto (P,M)).comp (hb.prodMk_nhds hy)).congr' (hf.mono (fun _ e => e.symm))

theorem small_gram {I : Type} [Fintype I] (D : Mat I)
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) (i : I) :
    Tendsto (fun n => ((s n)^2 • D) i) atTop (𝓝 0) := by
  simpa using! (hs.pow 2).smul (tendsto_const_nhds (x := D i))

end PLDR.Metric
