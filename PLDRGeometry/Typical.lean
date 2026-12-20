module

public import PLDRGeometry.Wires

@[expose] public section

/-! A direct information-density proof for the dense-score rate. We restrict
the alphabet to the positive singular-value support, so there are no log zeros. -/
noncomputable section
open Finset Filter Topology PLDR.Wires
namespace PLDR.Coding

abbrev Word (A : Type) (n : ℕ) := Fin n → A
variable {A : Type} [Fintype A]

structure Source (A : Type) [Fintype A] where
  p : A → ℝ
  pos : ∀ a, 0 < p a
  total : ∑ a, p a = 1

namespace Source
variable (P : Source A)

def entropy := ∑ a, P.p a * (-bits (P.p a))
def centered (a : A) := -bits (P.p a) - P.entropy
def variance := ∑ a, P.p a * P.centered a ^ 2
def prob {n : ℕ} (x : Word A n) := ∏ i, P.p (x i)
def dev {n : ℕ} (x : Word A n) := ∑ i, P.centered (x i)

theorem prob_pos {n : ℕ} (x : Word A n) : 0 < P.prob x :=
  prod_pos fun _ _ => P.pos _

theorem mass (n : ℕ) : (∑ x : Word A n, P.prob x) = 1 := by
  unfold prob Word
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => A) (fun _ a => P.p a)]
  simp [P.total]

theorem dev_log {n : ℕ} (x : Word A n) :
    P.dev x = -bits (P.prob x) - n * P.entropy := by
  unfold dev centered prob bits
  rw [Real.logb_prod _ _ (fun i _ => (P.pos (x i)).ne')]
  simp [sum_sub_distrib]

theorem centered_mean : ∑ a, P.p a * P.centered a = 0 := by
  unfold centered
  simp only [mul_sub,sum_sub_distrib,← sum_mul,P.total,one_mul]
  exact sub_self _

/-- Variance of the sum of independent information increments. -/
theorem second (n : ℕ) :
    ∑ x : Word A n, P.prob x * P.dev x ^ 2 = n * P.variance := by
  induction n with
  | zero => simp [dev]
  | succ n ih =>
    have h (x : Word A n) : (∑ a, (P.p a * P.prob x) * (P.centered a + P.dev x)^2) =
        P.variance * P.prob x + P.prob x * P.dev x ^ 2 := by
      have e (a : A) : (P.p a * P.prob x) * (P.centered a + P.dev x)^2 =
          P.p a * P.centered a ^ 2 * P.prob x +
          P.p a * P.centered a * (2 * P.prob x * P.dev x) +
          P.p a * (P.prob x * P.dev x ^ 2) := by ring
      simp only [e, sum_add_distrib, ← sum_mul, P.centered_mean, P.total, zero_mul,
        add_zero, one_mul,variance]
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => A)), Fintype.sum_prod_type_right]
    have recsum : (∑ x : Word A n, ∑ a, (P.p a * P.prob x) * (P.centered a + P.dev x)^2) =
        (↑(n+1) : ℝ) * P.variance := by
      simp_rw [h]
      rw [sum_add_distrib, ← mul_sum,P.mass,ih]
      push_cast; ring
    refine Eq.trans ?_ recsum
    refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    unfold prob dev
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    simp [Fin.consEquiv_apply]

def typical (n : ℕ) (δ : ℝ) : Finset (Word A n) :=
  univ.filter fun x => |P.dev x| ≤ n * δ

theorem tail_bound [DecidableEq A] {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    (∑ x ∈ (P.typical n δ)ᶜ, P.prob x) ≤ P.variance / δ^2 / n := by
  let T := P.typical n δ
  have ht : (∑ x ∈ Tᶜ, P.prob x) * (n * δ)^2 ≤ n * P.variance := by
    rw [sum_mul, ← P.second]
    refine le_trans (b := ∑ x ∈ Tᶜ, P.prob x * P.dev x ^ 2) ?_ ?_
    · apply sum_le_sum
      intro x hx
      have hm : ↑n * δ < |P.dev x| := by
        simpa [T, typical] using hx
      exact mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_left₀ (by positivity) hm.le 2) (P.prob_pos x).le
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (P.prob_pos i).le (_root_.sq_nonneg _)
  have hn' : 0 < (n:ℝ) := by positivity
  apply (le_div_iff₀ hn').mpr
  apply (le_div_iff₀ (by positivity : 0 < δ^2)).mpr
  apply le_of_mul_le_mul_left _ hn'
  unfold T at ht
  linarith only [ht]

theorem tail_limit [DecidableEq A] {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n : ℕ => ∑ x ∈ (P.typical n δ)ᶜ, P.prob x) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => P.variance / δ^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => sum_nonneg fun x _ => (P.prob_pos x).le)
    ((eventually_gt_atTop 0).mono fun n hn => P.tail_bound hn hd)

theorem typical_upper {n : ℕ} {δ : ℝ} (ht : (P.typical n δ).Nonempty) :
    bits (P.typical n δ).card ≤ n * (P.entropy + δ) := by
  let T := P.typical n δ
  obtain ⟨x,hx,hmin⟩ := exists_min_image T (fun x => P.prob x) ht
  have hm : (T.card : ℝ) * P.prob x ≤ 1 := by
    rw [← P.mass n]
    calc
      _ = ∑ _y ∈ T, P.prob x := by simp
      _ ≤ ∑ y ∈ T, P.prob y := sum_le_sum hmin
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (P.prob_pos y).le
  have hxp := P.prob_pos x
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ht
  have hlog := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (mul_pos hcard hxp)
    zero_lt_one).mpr hm
  rw [Real.logb_mul hcard.ne' hxp.ne',Real.logb_one] at hlog
  have h := (abs_le.mp (mem_filter.mp hx).2).2
  rw [dev_log] at h
  change bits T.card ≤ _
  unfold bits at *
  linarith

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
  have hxp := P.prob_pos x
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hlog := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) zero_lt_one
    (by positivity)).mpr hm
  rw [Real.logb_one,Real.logb_mul (by norm_num) (by positivity),
    Real.logb_mul hc.ne' hxp.ne',show Real.logb 2 2 = 1 by
      rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']] at hlog
  have h := (abs_le.mp (mem_filter.mp (sub hx)).2).1
  rw [dev_log] at h
  unfold bits at *
  linarith

end Source
end PLDR.Coding
