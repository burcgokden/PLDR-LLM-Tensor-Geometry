module
public import Proofs.Regular

/-! Dimension bounds for competing panels. Each call factors through
the score row. Constant directions in the residual and in vocabulary
space disappear in the two centering operations. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset
open scoped Matrix.Norms.Elementwise ContDiff

variable {Θ I H C T O B : Type} {M : ℕ}
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype I] [Nonempty I]
  [Fintype B] [Fintype C] [Fintype O] [Fintype H]

omit [Fintype O] in
theorem via (A : C × O → Θ × Mat I → ℝ) (θ : Θ)
    (ha : ∀ u t, AnalyticAt ℝ (A u) (t,0)) (hi : Function.Injective (jac A θ))
    (z : C → Θ × Mat I → B → ℝ) (g : C → (B → ℝ) → O → ℝ)
    (hz : ∀ j t i, ContDiffAt ℝ ω (fun y => z j y i) (t,0))
    (hg : ∀ j v i, ContDiffAt ℝ ω (fun y => g j y i) v)
    (he : ∀ j L i, A (j,i) (θ,L) = g j (z j (θ,L)) i) :
    (Fintype.card I+1).choose 2-1 ≤ Fintype.card C * Fintype.card B := by
  let Z (u : C × B) (y : Θ × Mat I) := z u.1 y u.2
  have za (u : C × B) (t : Θ) : AnalyticAt ℝ (Z u) (t,0) := (hz u.1 t u.2).analyticAt
  have h : Function.Injective (jac Z θ) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro L hl
    apply hi
    rw [map_zero]
    funext ⟨j,i⟩
    have hd : HasDerivAt (fun s : ℝ => z j (θ,s • L.val)) 0 0 := by
      apply hasDerivAt_pi.mpr
      intro k
      have e := line_derivative Z za θ L (j,k)
      rw [hl] at e
      exact e
    have q := ((hg j (z j (θ,0)) i).differentiableAt (by simp)).hasFDerivAt
    have u := q.comp_hasDerivAt_of_eq (0:ℝ) hd (by simp)
    have a := line_derivative A ha θ L (j,i)
    simp only [he] at a
    rw [map_zero] at u
    exact a.unique u
  simpa [dimension,Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective h

def offset (k : B) (v : B → ℝ) (i : {i // i ≠ k}) := v i - v k

def restore [DecidableEq B] (k : B) (v : {i // i ≠ k} → ℝ) (i : B) :=
  if h : i ≠ k then v ⟨i,h⟩ else 0

omit [Fintype B] in
theorem restore_offset [DecidableEq B] (k : B) (v : B → ℝ) :
    restore k (offset k v) = fun i => v i - v k := by
  funext i
  by_cases a : i = k <;> simp [restore,offset,a]

theorem restore_smooth [DecidableEq B] (k : B) (v : {i // i ≠ k} → ℝ) (i : B) :
    ContDiffAt ℝ ω (fun x => restore k x i) v := by
  unfold restore
  split
  · fun_prop
  · exact contDiffAt_const

omit [Fintype O] in
theorem via_shift [DecidableEq B] (k : B) (A : C × O → Θ × Mat I → ℝ) (θ : Θ)
    (ha : ∀ u t, AnalyticAt ℝ (A u) (t,0)) (hi : Function.Injective (jac A θ))
    (z : C → Θ × Mat I → B → ℝ) (g : C → (B → ℝ) → O → ℝ)
    (hz : ∀ j t i, ContDiffAt ℝ ω (fun y => z j y i) (t,0))
    (hg : ∀ j v i, ContDiffAt ℝ ω (fun y => g j y i) v)
    (he : ∀ j L i, A (j,i) (θ,L) = g j (z j (θ,L)) i)
    (hs : ∀ j v a, g j (fun i => v i - a) = g j v) :
    (Fintype.card I+1).choose 2-1 ≤ Fintype.card C * (Fintype.card B-1) := by
  rw [← Fintype.card_subtype_compl (p:=fun i => i = k) |>.trans
    (by simp : Fintype.card B - Fintype.card {i // i = k} = Fintype.card B - 1)]
  apply via A θ ha hi (fun j y => offset k (z j y)) (fun j x => g j (restore k x))
  · exact fun j t i => (hz j t _).sub (hz j t k)
  · exact fun j x i => (hg j _ i).comp x (contDiffAt_pi.mpr (restore_smooth k x))
  · intro j L i
    rw [restore_offset,hs,he]

theorem mean_shift [Nonempty B] (x : B → ℝ) (a : ℝ) :
    removeMean (fun i => x i - a) = removeMean x := by
  funext i
  have c : (Fintype.card B : ℝ) ≠ 0 := by positivity
  simp [removeMean,Finset.sum_sub_distrib]
  field_simp
  ring

theorem bottleneck [Nonempty O] [NeZero M] (p : Reuse.Floors) (hp : p.valid)
    (r : Panel I O C T) (hr : Allowed r)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (h : Regular W F) (θ : Θ) (hi : Function.Injective (jac (logit p r W F) θ)) :
    (Fintype.card I+1).choose 2-1 ≤
      Fintype.card C * min (Fintype.card I) (min (M-1) (Fintype.card O-1)) := by
  classical
  let z (j : C) (y : Θ × Mat I) := score p (W y.1) (F y.1) r j y.2
  let v (j : C) (y : Θ × Mat I) := hidden p (W y.1) (F y.1) r j y.2
  let u (j : C) (y : Θ × Mat I) := raw p (W y.1) (F y.1) r j y.2
  let g (j : C) (x : Fin M → ℝ) := removeMean (projectLogits p (W θ) (F θ) j x)
  have hz (j : C) (t : Θ) (i : I) : ContDiffAt ℝ ω (fun y => z j y i) (t,0) :=
    smooth_score p r hp hr h contDiffAt_fst (L:=Prod.snd) (by intros; fun_prop) j i
  have hv (j : C) (t : Θ) (i : Fin M) : ContDiffAt ℝ ω (fun y => v j y i) (t,0) :=
    smooth_residual p r hp hr h contDiffAt_fst (hz j t) j i
  have hu (j : C) (t : Θ) (i : O) : ContDiffAt ℝ ω (fun y => u j y i) (t,0) :=
    smooth_output p hp h contDiffAt_fst (hv j t) j i
  have hg (j : C) (x : Fin M → ℝ) (i : O) : ContDiffAt ℝ ω (fun y => g j y i) x :=
    smooth_mean (u:=projectLogits p (W θ) (F θ) j)
      (smooth_output p hp h (t:=fun _ => θ) contDiffAt_const (v:=id) (by intros; fun_prop) j) i
  have hs (j : C) (x : Fin M → ℝ) (a : ℝ) : g j (fun i => x i - a) = g j x := by
    let c := (W θ).other.out *ᵥ (F θ).other j
    have e : (fun i => x i - a) + c + (W θ).other.bias =
        fun i => (x + c + (W θ).other.bias) i - a := by
      funext i
      simp only [Pi.add_apply]
      ring
    have l : layer (W θ).other p.e (fun i => x i - a) ((F θ).other j) =
        layer (W θ).other p.e x ((F θ).other j) := by
      funext i
      unfold c at e
      simp only [layer,unitGain,e,mean_shift]
    unfold g
    apply congrArg removeMean
    funext i
    simp only [projectLogits,suffix,l]
  have ha := analytic p r hp hr h
  have mulmin (d e : ℕ) : Fintype.card C * min d e =
      min (Fintype.card C * d) (Fintype.card C * e) := by
    rcases le_total d e with a|a
    · rw [min_eq_left a,min_eq_left (Nat.mul_le_mul_left _ a)]
    · rw [min_eq_right a,min_eq_right (Nat.mul_le_mul_left _ a)]
  rw [mulmin,mulmin,le_min_iff,le_min_iff]
  refine ⟨?_,?_,?_⟩
  · apply via _ θ ha hi z (fun j a => g j (residual p r (W θ) (F θ) j a)) hz
    · intro j y i
      exact (hg j _ i).comp y (contDiffAt_pi.mpr
        (smooth_residual p r hp hr h (t:=fun _ => θ) contDiffAt_const
          (z:=id) (by intros; fun_prop) j))
    · intros; rfl
  · simpa only [Fintype.card_fin] using
      via_shift (0 : Fin M) _ θ ha hi v g hv hg (by intros; rfl) hs
  · exact via_shift (Classical.arbitrary O) _ θ ha hi u (fun _ => removeMean) hu
      (fun _ _ i => smooth_mean (u:=id) (by intros; fun_prop) i) (by intros; rfl)
      (fun _ => mean_shift)

end PLDR.Metric.Network
