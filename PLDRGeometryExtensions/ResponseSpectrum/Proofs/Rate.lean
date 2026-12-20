module
public import Proofs.Typical

@[expose] public section
noncomputable section
namespace PLGACompression
open Matrix Finset Filter Topology

namespace Source
variable {A : Type} [Fintype A] (P : Source A)
theorem typical_lower {n : ℕ} {δ : ℝ} (S : Finset (Word A n))
    (sub : S ⊆ P.typical n δ) (massS : 1 ≤ 2 * ∑ x ∈ S, P.prob x) :
    S.Nonempty ∧ (n:ℝ) * (P.entropy - δ) - 1 ≤ bits S.card := by
  have hs : S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem] at massS
    norm_num at massS
  refine ⟨hs,?_⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun x => P.prob x) hs
  have hm : 1 ≤ 2 * ((S.card:ℝ) * P.prob x) :=
    massS.trans (mul_le_mul_of_nonneg_left (by simpa using sum_le_card_nsmul S _ _ hmax)
      (by norm_num))
  have hxp := lt_of_le_of_ne (P.prob_nn x) (Ne.symm (mem_filter.mp (sub hx)).2.1)
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hlog := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) zero_lt_one
    (by positivity)).mpr hm
  rw [Real.logb_one,Real.logb_mul (by norm_num) (by positivity),
    Real.logb_mul hc.ne' hxp.ne',show Real.logb 2 2 = 1 by
      rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']] at hlog
  have h := (abs_le.mp (mem_filter.mp (sub hx)).2.2).1
  rw [dev_log _ _ hxp.ne'] at h
  unfold bits at *
  linarith


variable [DecidableEq A]

theorem coding : ∃ s : (n : ℕ) → Finset (Word A n),
    Tendsto (fun n => bits (s n).card / n) atTop (𝓝 P.entropy) ∧
    Tendsto (fun n => ∑ x ∈ (s n)ᶜ, P.prob x) atTop (𝓝 0) := by
  let δ (n : ℕ) := 1 / Real.sqrt (Real.sqrt n)
  let s (n : ℕ) := P.typical n (δ n)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hn
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hs)
  have hu : Tendsto (fun n : ℕ => P.variance / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have ht : Tendsto (fun n => ∑ x ∈ (s n)ᶜ, P.prob x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sum_nonneg fun _ _ => P.prob_nn _) ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    refine le_trans (P.tail_bound h (show 0 < δ n by unfold δ; positivity)) (le_of_eq ?_)
    dsimp [δ]
    rw [div_pow,Real.sq_sqrt (by positivity),one_pow]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  refine ⟨s,?_,ht⟩
  have hsmall : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have lo : Tendsto (fun n => P.entropy - δ n - 1/n) atTop (𝓝 P.entropy) := by
    simpa using ((tendsto_const_nhds (x:=P.entropy)).sub hd).sub hsmall
  have up : Tendsto (fun n => P.entropy + δ n) atTop (𝓝 P.entropy) := by
    simpa using (tendsto_const_nhds (x:=P.entropy)).add hd
  have hboth : ∀ᶠ n in atTop, P.entropy - δ n - 1/n ≤ bits (s n).card / n ∧
      bits (s n).card / n ≤ P.entropy + δ n := by
    filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
      with n hn' htail
    have hhalf : 1 ≤ 2 * ∑ x ∈ s n, P.prob x := by
      have h := sum_add_sum_compl (s n) P.prob
      rw [P.mass] at h
      linarith
    obtain ⟨h,hlo⟩ := P.typical_lower (s n) (δ:=δ n) (Subset.rfl) hhalf
    have hn0 : 0 < (n:ℝ) := by positivity
    refine ⟨(le_div_iff₀ hn0).mpr ?_,(div_le_iff₀ hn0).mpr ?_⟩
    · rw [sub_mul,div_mul_cancel₀ _ hn0.ne',mul_comm]
      exact hlo
    · rw [mul_comm]
      exact P.typical_upper (δ:=δ n) h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up (hboth.mono fun _ h => h.1)
    (hboth.mono fun _ h => h.2)

theorem strong_converse (s : (n : ℕ) → Finset (Word A n)) (R : ℝ)
    (hr : R < P.entropy) (hb : ∀ᶠ n in atTop, bits (s n).card ≤ n * R) :
    Tendsto (fun n => ∑ x ∈ s n, P.prob x) atTop (𝓝 0) := by
  let δ := (P.entropy - R)/2
  have hd : 0 < δ := by unfold δ; linarith
  let r : ℝ := 2 ^ (-δ)
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hd)
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).add (P.tail_limit hd)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => P.prob_nn _) ?_
  filter_upwards [hb] with n hn
  let t := P.typical n δ
  have he : (∑ x ∈ s n, P.prob x) = ∑ x ∈ s n ∩ t, P.prob x + ∑ x ∈ s n \ t, P.prob x :=
    (sum_inter_add_sum_sdiff (s n) t P.prob).symm
  rw [he]
  refine add_le_add ?_ (sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2) fun _ _ _ => P.prob_nn _)
  by_cases hh : (s n ∩ t).Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image _ P.prob hh
    have hm : (∑ i ∈ s n ∩ t, P.prob i) ≤ (s n).card * P.prob x := by
      refine le_trans (b:=((s n ∩ t).card:ℝ)*P.prob x)
        (by simpa using sum_le_card_nsmul _ _ _ hmax) ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_left) (P.prob_nn _)
    have htyp := (mem_filter.mp (mem_inter.mp hx).2).2
    have hdev := (abs_le.mp htyp.2).1
    rw [P.dev_log x htyp.1] at hdev
    have hx0 := lt_of_le_of_ne (P.prob_nn x) htyp.1.symm
    have hc : 0 < ((s n).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,(mem_inter.mp hx).1⟩
    refine hm.trans ((Real.logb_le_logb (by norm_num : (1:ℝ)<2)
      (mul_pos hc hx0) (pow_pos hr0 n)).mp ?_)
    rw [Real.logb_mul hc.ne' hx0.ne',Real.logb_pow,show Real.logb 2 r = -δ from
      Real.logb_rpow (by norm_num) (by norm_num)]
    unfold bits at hn hdev
    unfold δ at *
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
    exact (pow_pos hr0 _).le

end Source

end PLGACompression
