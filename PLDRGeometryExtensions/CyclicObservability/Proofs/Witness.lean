module

public import Proofs.Limit

/-! Injectivity for the actual metric differential along any family of
vanishing native Grams, before passage to the logits. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric
open Matrix Wires Filter Topology Panel
open scoped Matrix.Norms.Elementwise

def panel {I C W : Type} [Fintype I] (es : List ℝ) (t : Bool) (δ : ℝ)
    (basis : W → Mat I) (constraint : W → ℝ) (col : C → I)
    (probe : C → I → ℝ) (mask : I → I → Bool) (D : ℕ → C → Mat I)
    (n : ℕ) : Matrix (Option C) W ℝ :=
  Matrix.of fun r w => match r with
  | none => constraint w
  | some j => (∑ i, probe j i * fderiv ℝ (entry es t (mask i (col j)) δ (col j))
      (D n j i) (basis w i)) / (slope * gain es)

variable {I C W : Type} [Fintype I] [Nonempty I] [DecidableEq I]

omit [Nonempty I] in
theorem center_entry (M : Mat I) (i a : I) :
    removeMean (M i) a = (M * (1-average I)) i a := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  simp [removeMean,Matrix.mul_apply,average,Finset.sum_mul,div_eq_mul_inv]

theorem witness [Fintype C] [Fintype W] [DecidableEq W]
    (es : List ℝ) (hne : es ≠ []) (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ)
    (basis : W → Mat I) (constraint : W → ℝ) (col : C → I)
    (probe : C → I → ℝ) (mask : I → I → Bool) (D : ℕ → C → Mat I)
    (hD : ∀ j i, Tendsto (fun n => D n j i) atTop (𝓝 0))
    (M : Matrix (Option C) W ℝ) (hin : Function.Injective M.mulVec)
    (h0 : ∀ w, constraint w = M none w)
    (h : ∀ j w, (∑ i, if mask i (col j) then
      probe j i * (basis w * (1-average I)) i (col j) else 0) = M (some j) w) :
    Tendsto (panel es t δ basis constraint col probe mask D) atTop (𝓝 M) ∧
    ∀ᶠ n in atTop, Function.Injective (panel es t δ basis constraint col probe mask D n).mulVec := by
  have hl : Tendsto (panel es t δ basis constraint col probe mask D) atTop (𝓝 M) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_pi_nhds.mpr
    intro w
    rcases j with _|j
    · rw [← h0]; exact tendsto_const_nhds
    have hn := (mul_pos slope_pos (gain_pos es he)).ne'
    have a := (limit es hne he t mask δ (col j) (probe j) (basis w)
      (fun n => D n j) (hD j)).div_const (slope * gain es)
    simp only [center_entry,mul_div_cancel_left₀ _ hn,h] at a
    exact a
  have hc : Continuous (volume : Matrix (Option C) W ℝ → ℝ) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
  refine ⟨hl,?_⟩
  filter_upwards [((hc.tendsto M).comp hl).eventually (isOpen_ne.mem_nhds
    ((volume_iff M).mpr hin))] with n h
  exact (volume_iff _).mp h

omit [Nonempty I] in
theorem window_sum {J : Type} [Fintype J] (f : J → I) (hi : Function.Injective f)
    (g : I → ℝ) :
    (∑ i, if i ∈ Finset.univ.image f then g i else 0) = ∑ j, g (f j) := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_image hi.injOn]

variable {d : ℕ} [NeZero d]

def cyclicPanel (es : List ℝ) (t : Bool) (δ : ℝ) (x : ZMod d → ℝ)
    (D : ℕ → Fin (d/2+1) → Mat (ZMod d)) :=
  panel es t δ (fun w : Coords d => expand (Pi.single w 1)) (fun w => cyclic x none w)
    (fun j : ZMod d × Fin (d/2+1) => j.1) (fun j i => x i ^ j.2.val)
    (fun i a => decide (i ∈ Finset.univ.image (pick (t := d/2) a)))
    (fun n j => D n j.2)

theorem cyclic_witness (hd : 3 ≤ d) (es : List ℝ) (hne : es ≠ [])
    (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ) (x : ZMod d → ℝ)
    (hx : Function.Injective x) (D : ℕ → Fin (d/2+1) → Mat (ZMod d))
    (hD : ∀ j i, Tendsto (fun n => D n j i) atTop (𝓝 0)) :
    Tendsto (cyclicPanel es t δ x D) atTop (𝓝 (cyclic x)) ∧
    ∀ᶠ n in atTop, Function.Injective (cyclicPanel es t δ x D n).mulVec := by
  unfold cyclicPanel
  refine witness es hne he t δ (fun w : Coords d => expand (Pi.single w 1)) (fun w => cyclic x none w)
    (fun j : ZMod d × Fin (d/2+1) => j.1) (fun j i => x i ^ j.2.val)
    (fun i a => decide (i ∈ Finset.univ.image (pick (t := d/2) a)))
    (fun n j => D n j.2) (fun j => hD j.2) (cyclic x) (Panel.full hd x hx)
    (fun _ => rfl) ?_
  rintro ⟨a,p⟩ w
  have hi : Function.Injective (pick (t := d/2) a) := by
    intro j k h
    have e := congrArg ZMod.val (add_left_cancel (show a + _ = a + _ from h))
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at e
    exact Fin.ext (by omega)
  simp only [decide_eq_true_eq,cyclic,of_apply,samples,moment]
  rw [window_sum _ hi]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end PLDR.Metric
