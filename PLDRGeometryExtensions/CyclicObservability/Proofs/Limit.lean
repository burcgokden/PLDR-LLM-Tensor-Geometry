module

public import Proofs.Metric

/-! Limit of the rescaled differential before the key-value and suffix maps. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric
open Matrix Wires Filter Topology

variable {I : Type} [Fintype I]

theorem smooth (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (i : I) :
    ContDiffAt ℝ 1 (fun x : I → ℝ => stack es x i) 0 := by
  induction es generalizing i with
  | nil => exact contDiffAt_apply ℝ (fun _ => ℝ) _ _
  | cons e es ih =>
    have h := ih (fun x hx => he x (by simp [hx]))
    have hp : 0 < e := he e (by simp)
    have a (j : I) : ContDiffAt ℝ 1 (fun x : I → ℝ => removeMean (stack es x) j) 0 :=
      (h j).sub ((ContDiffAt.sum (s := Finset.univ) (fun k _ => h k)).div_const _)
    have b := ((ContDiffAt.sum (s := Finset.univ) (fun k _ => (a k).pow 2)).div_const
      (Fintype.card I : ℝ)).add (contDiffAt_const (c := e))
    have u := b.sqrt (by simp [stack_zero,removeMean,hp.ne'])
    exact (a i).div u (by simp [stack_zero,removeMean,Real.sqrt_ne_zero'.mpr hp])

theorem entry_smooth (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (t b : Bool) (δ : ℝ) (j : I) :
    ContDiffAt ℝ 1 (entry es t b δ j) 0 := by
  have a (r : ℝ) : ContDiffAt ℝ 1 (fun x : I → ℝ => activation (stack es x j+r)) 0 := by
    have u := (smooth es he j).add (contDiffAt_const (c := r))
    exact (u.pow 2).div (contDiffAt_const.add (u.neg.exp)) (by dsimp; positivity)
  cases t <;> cases b
  · exact ((a 0).add contDiffAt_const).sub contDiffAt_const
  · exact ((a 1).add contDiffAt_const).sub contDiffAt_const
  · exact contDiffAt_const
  · exact (a 1).add contDiffAt_const

theorem differential [Nonempty I] (es : List ℝ) (hne : es ≠ []) (h : ∀ e ∈ es, 0 < e)
    (t b : Bool) (δ : ℝ) (j : I) (v : I → ℝ) :
    fderiv ℝ (entry es t b δ j) 0 v =
      if b then slope * gain es * removeMean v j else 0 := by
  have a := (entry_smooth es h t b δ j).differentiableAt (by decide)
  have c : HasDerivAt (fun z : ℝ => z • v) v 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const v
  have d : HasFDerivAt (entry es t b δ j) (fderiv ℝ (entry es t b δ j) 0) ((0:ℝ) • v) :=
    by simpa using a.hasFDerivAt
  have y := d.comp_hasDerivAt 0 c
  have u := (binary t b δ).comp_of_eq 0 (stack_path es hne h v j)
    (by simp [stack_zero])
  have e : fderiv ℝ (entry es t b δ j) 0 v =
      (if b then slope else 0) * (gain es * removeMean v j) := y.unique u
  rw [e]
  cases b <;> simp [mul_assoc]

theorem limit [Nonempty I] (es : List ℝ) (hne : es ≠ []) (h : ∀ e ∈ es, 0 < e)
    (t : Bool) (mask : I → I → Bool) (δ : ℝ) (a : I) (probe : I → ℝ)
    (L : Mat I) (D : ℕ → Mat I) (hD : ∀ i, Tendsto (fun n => D n i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, probe i * fderiv ℝ (entry es t (mask i a) δ a) (D n i) (L i))
      atTop (𝓝 (slope * gain es *
        ∑ i, if mask i a then probe i * removeMean (L i) a else 0)) := by
  rw [Finset.mul_sum]
  apply tendsto_finsetSum
  intro i _
  have u := (entry_smooth es h t (mask i a) δ a).continuousAt_fderiv (by decide)
  have v := (((ContinuousLinearMap.apply ℝ ℝ (L i)).continuous.tendsto _).comp
    (u.tendsto.comp (hD i))).const_mul (probe i)
  simp only [ContinuousLinearMap.apply_apply,Function.comp_def,differential es hne h] at v
  cases e : mask i a <;> simp [e,mul_left_comm,mul_comm,mul_assoc] at v ⊢ <;> exact v

end PLDR.Metric
