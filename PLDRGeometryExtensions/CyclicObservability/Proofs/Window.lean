module

public import Proofs.RotaryBias
public import Proofs.Frame

/-! The rotary window obstruction also holds for analytic hidden states
varying with the model. Every positive probe count is covered on a
single open dense set. This addresses feasibility of the frame only. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible.Rotary
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise ContDiff

variable {a d M : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

abbrev Model (Θ : Type) (d M : ℕ) := Θ × Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ)

def earlier (freq : ℕ → ℝ) (H : Model Θ d M → Matrix (Fin a) (Fin M) ℝ)
    (p : Model Θ d M) : Matrix (Fin a) (Fin d) ℝ :=
  affine freq (H p) p.2

theorem earlier_analytic (freq : ℕ → ℝ) (H : Model Θ d M → Matrix (Fin a) (Fin M) ℝ)
    (ha : ∀ i j p, AnalyticAt ℝ (fun y => H y i j) p)
    (i : Fin a) (j : Fin d) (p : Model Θ d M) :
    AnalyticAt ℝ (fun y => earlier freq H y i j) p := by
  apply ContDiffAt.analyticAt
  have g (k : Fin d) : ContDiffAt ℝ ω
      (fun y : Model Θ d M => (H y*y.2.1) i k + y.2.2 k) p := by
    simp only [Matrix.mul_apply]
    apply ContDiffAt.add _ (by fun_prop)
    apply ContDiffAt.sum
    intro l _
    exact (ha i l p).contDiffAt.mul (by fun_prop)
  simp only [earlier,affine,of_apply,turn]
  split
  · split
    · exact (contDiffAt_const.mul (g _)).sub (contDiffAt_const.mul (g _))
    · exact (contDiffAt_const.mul (g _)).add (contDiffAt_const.mul (g _))
  · exact g _

def HasFrame (Q : Matrix (Fin a) (Fin d) ℝ) (ν : ℕ) : Prop :=
  ∃ U : Matrix (Fin a) (Fin ν) ℝ, Uᵀ * U = 1 ∧ Qᵀ * U = 0

theorem generic_frame_iff (freq : ℕ → ℝ) (hd : Function.Injective (nodes (d:=d) freq))
    (H : Model Θ d M → Matrix (Fin a) (Fin M) ℝ)
    (ha : ∀ i j p, AnalyticAt ℝ (fun y => H y i j) p) :
    ∃ G : Set (Model Θ d M), IsOpen G ∧ Dense G ∧
      ∀ p ∈ G, (earlier freq H p).rank = min a d ∧
        ∀ ν : ℕ, 1 ≤ ν → (HasFrame (earlier freq H p) ν ↔ d + ν ≤ a) := by
  obtain ⟨G,ho,hg,h⟩ := windows freq hd (earlier freq H) (earlier_analytic freq H ha)
    (0,0,biasVector d) (by
      ext i j
      simp only [earlier,affine,of_apply,Matrix.mul_zero,Matrix.zero_apply,zero_add,rotated_input])
  refine ⟨G,ho,hg,fun p hp => ⟨(h p hp).1,fun ν hν => ⟨?_,?_⟩⟩⟩
  · rintro ⟨U,hU,hu⟩
    exact (h p hp).2 ν hν U hU hu
  · intro hlen
    obtain ⟨U,hU,hu,_⟩ := frame a d ν hlen (earlier freq H p)
    exact ⟨U,hU,hu⟩

theorem window_counts (a d ν k : ℕ) (hk : 1 ≤ k) :
    (d + ν ≤ a ↔ d + ν + 1 ≤ a + 1) ∧
    ((∀ j : Fin k, d + ν ≤ a + j.val) ↔ d + ν + k ≤ a + k) := by
  refine ⟨by omega,⟨fun h => ?_,fun h j => by omega⟩⟩
  have e := h ⟨0,hk⟩
  simp only [add_zero] at e
  omega

end PLDR.Visible.Rotary
