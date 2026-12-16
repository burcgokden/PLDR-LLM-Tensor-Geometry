import PLDRGeometry.Model

/-! The lower limit is expressed by eventual lower bounds, including when costs
per copy are unbounded. Only the infimum calculation uses finite limsups. -/
noncomputable section
open Finset Filter Topology PLDR.Wires
namespace PLDR.Coding

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
variable [Nonempty L] {b ell W : ℝ}

/-- L indexes a pair of token positions. Reordering the two token wires
gives one equality test on L^n. A labels positive singular values. -/
abbrev Laws (A L : Type) [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    (b ell W : ℝ) :=
  ∀ n : ℕ, WireLaw (dense (Word A n) (Word L n)) (n*b) ell W

def rates (P : Source A) (law : Laws A L b ell W) : Set ℝ :=
  {r | ∃ (c : ℕ → ℝ) (m : ℕ → ℕ) (e : ℕ → ℝ),
    (∀ᶠ n in atTop, 0 < m n ∧ ∃ X, (law n).feasible X (c n) (m n) ∧
      errSq X (target P (dense (Word A n) (Word L n))) = e n) ∧
    Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun n => bits (m n) / n) atTop (𝓝 0) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun n => c n / n) ∧
    r = limsup (fun n => c n / n) atTop}

variable (P : Source A) (law : Laws A L b ell W)

theorem upper_rate (hl : 0 ≤ ell) {δ : ℝ} (hd : 0 < δ) :
    ∃ r ∈ rates P law, r ≤ b + ell * (P.entropy + δ) := by
  let e := fun n : ℕ => ∑ x ∈ (P.typical n δ)ᶜ, P.prob x
  let c := fun n : ℕ => n*b + ell * bits (P.typical n δ).card
  have he : Tendsto e atTop (𝓝 0) := P.tail_limit hd
  have hfin := (he.eventually_le_const (by norm_num : (0:ℝ)<1/4)).mono
    (fun n hn => achievability P _ dense_unit (law n) hl hn)
  have hbound : ∀ᶠ n in atTop, c n / n ≤ b + ell * (P.entropy + δ) := by
    filter_upwards [hfin,eventually_gt_atTop 0] with n h hn
    apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
    rw [mul_comm]
    exact h.1
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ c n / n := by
    filter_upwards [hfin] with n hn
    obtain ⟨X,hX,_⟩ := hn.2
    exact div_nonneg ((law n).length hX) (by positivity)
  refine ⟨limsup (fun n => c n / n) atTop, ?_,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hnonneg) hbound⟩
  refine ⟨c,fun _ => 1,e,?_,he,?_,⟨_,eventually_map.mpr hbound⟩,rfl⟩
  · exact hfin.mono fun n hn => ⟨zero_lt_one,hn.2⟩
  · simp only [bits,Nat.cast_one,Real.logb_one,zero_div]
    exact tendsto_const_nhds

/-- Every rate strictly below the predicted cost is eventually exceeded.
No upper bound on cost per copy is needed, even along a subsequence. -/
theorem eventual_lower (hl : 0 ≤ ell) (hw : 0 ≤ W)
    {c e : ℕ → ℝ} {m : ℕ → ℕ}
    (hrep : ∀ᶠ n in atTop, 0 < m n ∧ ∃ X, (law n).feasible X (c n) (m n) ∧
      errSq X (target P (dense (Word A n) (Word L n))) = e n)
    (herr : Tendsto e atTop (𝓝 0))
    (hm : Tendsto (fun n => bits (m n) / n) atTop (𝓝 0))
    {q : ℝ} (hq : q < b + ell * P.entropy) :
    ∀ᶠ n in atTop, q < c n / n := by
  have near : Tendsto (fun k : ℕ => b + ell * (P.entropy - 1/((k:ℝ)+1))) atTop
      (𝓝 (b + ell * P.entropy)) := by
    simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat.const_sub P.entropy).const_mul
      ell).const_add b)
  obtain ⟨k,hk⟩ := (near.eventually (lt_mem_nhds hq)).exists
  let δ := 1 / ((k:ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  change q < b + ell * (P.entropy - δ) at hk
  let D := ell + W * bits 2
  have small : Tendsto (fun n : ℕ => D / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have pen : Tendsto (fun n : ℕ => q + W * (bits (m n) / n) + D / n) atTop (𝓝 q) := by
    simpa using (((hm.const_mul W).const_add q).add small)
  filter_upwards [hrep, herr.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    (P.tail_limit hd).eventually_le_const (by norm_num : (0:ℝ) < 1/4),
    pen.eventually (gt_mem_nhds hk), eventually_gt_atTop 0] with n rep en tn pn hn
  obtain ⟨mn,X,hX,he⟩ := rep
  have h := converse P _ dense_unit (law n) hw hl tn hX mn (he.trans_le en)
  have hn' : 0 < (n:ℝ) := by positivity
  change q + W * (bits (m n) / n) + D / n < b + ell * (P.entropy - δ) at pn
  dsimp only [D] at pn
  field_simp at pn
  rw [div_lt_iff₀ hn'] at pn
  apply (lt_div_iff₀ hn').mpr
  linarith only [h,pn]

theorem lower_rate (hl : 0 ≤ ell) (hw : 0 ≤ W)
    {r : ℝ} (hr : r ∈ rates P law) :
    b + ell * P.entropy ≤ r := by
  obtain ⟨c,m,e,hrep,herr,hm,hbound,rfl⟩ := hr
  apply le_limsup_of_le hbound
  intro cap hcap
  by_contra! hlt
  obtain ⟨n,hn,hcn⟩ := ((eventual_lower P law hl hw hrep herr hm hlt).and hcap).exists
  exact (not_lt_of_ge hcn) hn

/-- Proposition A.5 on the dense score rate in singular coordinates, with the external wire laws
as arguments. Both the achievable infimum and its converse are proved. -/
theorem dense_rate (hl : 0 ≤ ell) (hw : 0 ≤ W) :
    sInf (rates P law) = b + ell * P.entropy := by
  obtain ⟨r,hr,_⟩ := upper_rate P law hl (by norm_num : (0:ℝ) < 1)
  have glb : IsGLB (rates P law) (b + ell * P.entropy) := by
    refine ⟨fun _ h => lower_rate P law hl hw h,?_⟩
    intro x hx
    have lim : Tendsto (fun n : ℕ => b + ell * (P.entropy + 1/((n:ℝ)+1))) atTop
        (𝓝 (b + ell * P.entropy)) := by
      simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat.const_add P.entropy).const_mul
        ell).const_add b)
    apply ge_of_tendsto lim
    apply Eventually.of_forall
    intro n
    obtain ⟨y,hy,hb⟩ := upper_rate P law hl (by positivity : (0:ℝ)<1/((n:ℝ)+1))
    exact (hx hy).trans hb
  exact glb.csInf_eq ⟨r,hr⟩

/-- Form the distribution on the support of the singular values. -/
def singularSource [Nonempty A] (σ : A → ℝ) (hs : ∀ a, 0 < σ a) : Source A where
  p a := σ a ^ 2 / sq σ
  pos a := by
    have hv : 0 < sq σ := sum_pos (fun i _ => pow_pos (hs i) _) univ_nonempty
    exact div_pos (pow_pos (hs a) 2) hv
  total := by
    have hv : 0 < sq σ := sum_pos (fun i _ => pow_pos (hs i) _) univ_nonempty
    rw [← sum_div]
    exact div_self hv.ne'

end PLDR.Coding
