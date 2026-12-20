module
public import Proofs.Radial

@[expose] public section
noncomputable section
namespace PLGAStability
open Matrix Finset Filter Topology
open PLDR
variable {I : Type} [Fintype I] [Nonempty I] {ε m : ℝ}

def gainSet (γ : I → ℝ) :=
  {q : ℝ | ∃ v : I → ℝ, ∑ i, v i = 0 ∧ PLDR.sq v = 1 ∧
    q = PLDR.sq (fun i => γ i * v i)}

def kappa (γ : I → ℝ) := Real.sqrt (sInf (gainSet γ))

def GainFloor (γ : I → ℝ) (g : ℝ) := ∃ j, ∀ i, i ≠ j → g ≤ |γ i|

omit [Nonempty I] in
lemma gain_nn (γ : I → ℝ) : 0 ∈ lowerBounds (gainSet γ) := by
  rintro _ ⟨v,_,_,rfl⟩; exact PLDR.sq_nonneg _

omit [Nonempty I] in
lemma normalize_witness (γ v : I → ℝ) (hs : ∑ i, v i = 0) (hv : 0 < PLDR.sq v) :
    PLDR.sq (fun i => γ i * v i) / PLDR.sq v ∈ gainSet γ := by
  unfold PLDR.sq at hv
  refine ⟨fun i => v i / Real.sqrt (PLDR.sq v), by rw [← sum_div,hs,zero_div],?_,?_⟩
  · simp only [PLDR.sq, div_pow, ← sum_div]
    rw [Real.sq_sqrt hv.le,div_self hv.ne']
  · simp only [← mul_div_assoc,PLDR.sq,div_pow,← sum_div]
    rw [Real.sq_sqrt hv.le]

omit [Nonempty I] in
lemma gain_nonempty [Nontrivial I] (γ : I → ℝ) : (gainSet γ).Nonempty := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let v := fun k : I => (if k=i then (1:ℝ) else 0) - (if k=j then 1 else 0)
  refine ⟨_,normalize_witness γ v (by simp [v,sum_sub_distrib]) ?_⟩
  exact lt_of_lt_of_le (show 0 < (v i)^2 by simp [v,hij])
    (single_le_sum (f:=fun k => (v k)^2) (fun _ _ => _root_.sq_nonneg _) (mem_univ i))

omit [Nonempty I] in
lemma kappa_le (γ v : I → ℝ) (hs : ∑ i, v i = 0) :
    kappa γ ^ 2 * PLDR.sq v ≤ PLDR.sq (fun i => γ i * v i) := by
  rcases (PLDR.sq_nonneg v).eq_or_lt with h|h
  · rw [← h,mul_zero]; exact PLDR.sq_nonneg _
  have ht := normalize_witness γ v hs h
  rw [kappa,Real.sq_sqrt (le_csInf ⟨_,ht⟩ (gain_nn γ))]
  exact (le_div_iff₀ h).mp (csInf_le ⟨0,gain_nn γ⟩ ht)

omit [Nonempty I] in
theorem gain_floor [Nontrivial I] {γ : I → ℝ} {g : ℝ} (hg : 0 < g)
    (hf : GainFloor γ g) : g / Real.sqrt (Fintype.card I) ≤ kappa γ := by
  classical
  obtain ⟨j,hj⟩ := hf
  have hc : 0 < (Fintype.card I:ℝ) := by positivity
  have h : g^2 / Fintype.card I ≤ sInf (gainSet γ) := by
    refine le_csInf (gain_nonempty γ) ?_
    rintro _ ⟨v,hs,hv,rfl⟩
    let s := univ.erase j
    have h1 : ∑ i ∈ s, v i = -v j := by
      have h := add_sum_erase univ v (mem_univ j)
      rw [hs] at h; exact eq_neg_of_add_eq_zero_right h
    have h2 : 1 ≤ (Fintype.card I : ℝ) * ∑ i ∈ s, v i ^2 := by
      have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) v
      have hc' : (s.card:ℝ) = Fintype.card I - (1:ℝ) := by
        simp [s,card_erase_of_mem,Nat.cast_sub (show 1 ≤ Fintype.card I by exact Fintype.card_pos)]
      simp only [one_mul,h1,neg_sq,one_pow,sum_const,nsmul_eq_mul,mul_one,hc'] at h
      have he : (v j)^2 + ∑ i ∈ s, v i^2 = 1 :=
        (add_sum_erase univ _ (mem_univ j)).trans hv
      linarith
    have h3 : g^2 * ∑ i ∈ s, v i^2 ≤ PLDR.sq (fun i => γ i * v i) := by
      rw [mul_sum]
      refine le_trans (b:=∑ i ∈ s, (γ i*v i)^2) (sum_le_sum ?_)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => _root_.sq_nonneg _)
      intro i hi
      rw [mul_pow,← sq_abs (γ i)]
      have := hj i (mem_erase.mp hi).1
      gcongr
    rw [div_le_iff₀ hc,mul_comm _ (Fintype.card I:ℝ)]
    linarith only [mul_le_mul_of_nonneg_left h2 (_root_.sq_nonneg g),
      mul_le_mul_of_nonneg_left h3 hc.le]
  simpa [Real.sqrt_div (by positivity : 0 ≤ g^2),Real.sqrt_sq hg.le,kappa] using Real.sqrt_le_sqrt h

omit [Nonempty I] in
theorem unit_gain [Nontrivial I] : kappa (fun _ : I => 1) = 1 := by
  have he : gainSet (fun _ : I => 1) = {1} := by
    obtain ⟨x,v,hv,hh,hx⟩ := gain_nonempty (fun _ : I => 1)
    ext q
    constructor
    · rintro ⟨w,_,hw,rfl⟩; simp [hw]
    · rintro rfl; exact ⟨v,hv,hh,by simpa using hh.symm⟩
  rw [kappa,he,csInf_singleton,Real.sqrt_one]

lemma observed_row {γ β x y : I → ℝ} (he : 0 < ε) (hm : 0 < m)
    (hx : m ≤ margin ε (center x)) (hy : m ≤ margin ε (center y)) :
    kappa γ ^ 2 * m ^ 3 * distSq (center x) (center y) ≤
      ε * distSq (normalize ε γ β x) (normalize ε γ β y) := by
  let v i := radial ε (center x) i - radial ε (center y) i
  have hc := kappa_le γ v (by simp [v,sum_sub_distrib,radial_center_sum])
  have hu : distSq (normalize ε γ β x) (normalize ε γ β y) =
      PLDR.sq (fun i => γ i * v i) := by
    simp [distSq,PLDR.normalize,v,mul_sub]
  rw [hu,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (radial_bound he hm _ _ hx hy) (_root_.sq_nonneg _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc he.le

end PLGAStability
