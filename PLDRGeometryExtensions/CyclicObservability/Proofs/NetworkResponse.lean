module
public import Proofs.Necessary
public import Proofs.Differential

/-! In the initial row normalization the residual output matrix is zero.
Every subsequent residual branch can vary. The Gram perturbation is
shared across calls with different native Grams. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset Filter Topology
open scoped Matrix.Norms.Elementwise ContDiff

variable {Θ I H C T O B : Type} {M : ℕ}
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype I] [Nonempty I]
  [Fintype O] [Fintype H]

theorem first_norm (w : ℕ → Residual I H) (f : ℕ → (I → ℝ) → H → ℝ)
    (hw : (w 0).out = 0) (x : I → ℝ) (a : ℝ) (es : List ℝ) (he : es ≠ []) :
    layers w f (fun i => x i - a) es = layers w f x es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    by_cases h : es = []
    · subst es
      have eq : (fun i => x i - a) + (w 0).bias = fun i => (x + (w 0).bias) i - a := by
        funext i
        simp only [Pi.add_apply]
        ring
      funext i
      simp only [layers,layer,List.length_nil,hw,zero_mulVec,add_zero,unitGain,eq,mean_shift]
    simp only [layers,ih h]

variable (p : Reuse.Floors) (r : Panel I O C T)
  (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype O] in
theorem shift (hp : p.valid) (θ : Θ) (hw : ((W θ).metric 0).out = 0)
    (j : C) (L : Mat I) (t : ℝ) : raw p (W θ) (F θ) r j (L + t • average I) =
      raw p (W θ) (F θ) r j L := by
  let D := gram p (W θ) (F θ) r j
  have eq : learned p (W θ) (F θ) (D + (L + t • average I)) =
      learned p (W θ) (F θ) (D + L) := by
    ext i k
    have z : (D + (L + t • average I)) i =
        fun a => (D + L) i a - (-(t * (1 / (Fintype.card I : ℝ)))) := by
      funext a
      simp [average,add_assoc]
    simp only [learned,Matrix.of_apply,z,first_norm _ _ hw _ _ _ hp.2.1]
  have op : operator p (W θ) (F θ) (D + (L + t • average I)) =
      operator p (W θ) (F θ) (D + L) := by unfold operator; rw [eq]
  unfold D at op
  have sc : score p (W θ) (F θ) r j (L + t • average I) =
      score p (W θ) (F θ) r j L := by
    funext k
    simp only [score,op]
  funext i
  simp only [raw,hidden,sc]

variable [Fintype C] [Fintype B]

def response (θ : Θ) (L : Mat I) (u : C × O) := logit p r W F u (θ,L)

theorem network_response (hp : p.valid) (hr : Allowed r) (h : Regular W F)
    (θ : Θ) (hw : ((W θ).metric 0).out = 0) :
    let f := response p r W F θ
    HasFDerivAt (fun Z : Matrix B I ℝ => f (Zᵀ * Z))
      (0 : Matrix B I ℝ →L[ℝ] (C × O → ℝ)) 0 ∧
    ∀ X Y : Matrix B I ℝ,
      (2:ℝ)⁻¹ • deriv (fun s : ℝ => deriv (fun t : ℝ =>
        let Z := s • X + t • Y
        f (Zᵀ * Z)) 0) 0 = fderiv ℝ f 0 (project (Xᵀ * Y)) := by
  intro f
  have smooth (L : Mat I) : ContDiffAt ℝ ω f L := by
    apply contDiffAt_pi.mpr
    intro u
    have hv (i : Fin M) : ContDiffAt ℝ ω
        (fun y => hidden p (W θ) (F θ) r u.1 y i) L :=
      smooth_residual p r hp hr h (t:=fun _ => θ) contDiffAt_const
        (z:=score p (W θ) (F θ) r u.1)
        (smooth_score p r hp hr h (t:=fun _ => θ) contDiffAt_const
          (L:=id) (by intros; fun_prop) u.1) u.1 i
    exact smooth_mean (u:=raw p (W θ) (F θ) r u.1)
      (smooth_output p hp h (t:=fun _ => θ) contDiffAt_const hv u.1) u.2
  have hd (L) := (smooth L).differentiableAt (by simp)
  have hc := (smooth 0).continuousAt_fderiv (by simp)
  have hi (t : ℝ) : f (0 + t • average I) = f 0 := by
    funext i
    simp only [f,response,logit,shift p r W F hp θ hw]
  simpa only [zero_add] using And.intro (zero_response (B:=B) f 0 (hd 0))
    (mixed (B:=B) f 0 (Eventually.of_forall hd) hc hi)

end PLDR.Metric.Network
