module

public import RealCore.Definitions

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! Greedy coverage, an explicit stopping time and the one-wire rate. Geometry supplies the mean trace
and the gain at each stage. The output cut and construction separately
supply the two numerical bounds on the wire dimension. -/
noncomputable section
namespace PLDR.Wires
open Filter Topology

/-- With uncovered dimension h and projected trace w, a translate gains
at least its trace. It suffices that the mean trace be at least p times h. -/
theorem greedy {J : Type} [Fintype J] [Nonempty J]
    (h : List J → ℕ) (w : List J → J → ℝ) {p : ℝ} (hp : p ≤ 1)
    (mean : ∀ s, (Fintype.card J : ℝ) * (h s * p) ≤ ∑ j, w s j)
    (gain : ∀ s j, w s j ≤ (h s : ℝ) - h (j :: s))
    (m : ℕ) (stop : h [] * (1 - p)^m < 1) :
    ∃ s, s.length = m ∧ h s = 0 := by
  have step (s : List J) : ∃ j, (h (j :: s) : ℝ) ≤ h s * (1 - p) := by
    have havg : (∑ _j : J, h s * p) ≤ ∑ j, w s j := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using mean s
    obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty havg
    exact ⟨j, by linarith only [hj, gain s j]⟩
  have decay (n : ℕ) : ∃ s, s.length = n ∧ (h s : ℝ) ≤ h [] * (1 - p)^n := by
    induction n with
    | zero => exact ⟨[], by simp⟩
    | succ n ih =>
      obtain ⟨s, hs, bound⟩ := ih
      obtain ⟨j, hj⟩ := step s
      refine ⟨j :: s, by simp [hs], hj.trans ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hp)
  obtain ⟨s, hs, bound⟩ := decay m
  have lt : h s < 1 := by exact_mod_cast bound.trans_lt stop
  exact ⟨s, hs, by omega⟩

/-- At the prescribed length the uncovered dimension is strictly below one.
The bound holds even at full density p = 1. -/
theorem cover_stop {D p : ℝ} (hD : 0 < D) (hp : 0 < p) (hp' : p ≤ 1) :
    D * (1-p)^⌈(1 + Real.log D) / p⌉₊ < 1 := by
  let m := ⌈(1 + Real.log D) / p⌉₊
  have hm : 1 + Real.log D ≤ (m : ℝ) * p :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc
    D * (1-p)^m ≤ D * Real.exp (-p)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h m) hD.le
    _ = Real.exp (Real.log D + m * (-p)) := by
      rw [Real.exp_add, Real.exp_log hD, Real.exp_natCast_mul]
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)

private theorem log_overhead (K : ℝ) (hK : 0 < K) :
    Tendsto (fun n : ℕ => bits (K * n) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => bits n / n) atTop (𝓝 0) := by
    have hl := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    simpa [bits, Real.logb, Function.comp_def, div_right_comm] using
      ((hl.comp hn).div_const (Real.log 2))
  have lim := ((tendsto_const_nhds (x := bits K)).div_atTop hn).add small
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  simp only [bits, Real.logb_mul hK.ne' (by positivity : (n : ℝ) ≠ 0), add_div]

/-- The linear overhead in a bound on the auxiliary dimension disappears
in the logarithmic rate. In the application a = d²/r and K = 2 + 2 log d. -/
theorem wire_rate (m : ℕ → ℕ) {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (bounds : ∀ᶠ n in atTop, a^n ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ a^n * (K * n)) :
    Tendsto (fun n => bits (m n) / (n : ℝ)) atTop (𝓝 (bits a)) := by
  have upper := (log_overhead K hK).const_add (bits a)
  rw [add_zero] at upper
  have hb : (1 : ℝ) < 2 := by norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [bounds, eventually_gt_atTop 0] with n h hn
    have lo := Real.logb_le_logb_of_le hb (pow_pos ha n) h.1
    rw [Real.logb_pow, mul_comm] at lo
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr lo
  · filter_upwards [bounds, eventually_gt_atTop 0] with n h hn
    have hi := Real.logb_le_logb_of_le hb ((pow_pos ha n).trans_le h.1) h.2
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at hi
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    rw [add_mul, div_mul_cancel₀ _ (by positivity), mul_comm (bits a)]
    exact hi

end PLDR.Wires
