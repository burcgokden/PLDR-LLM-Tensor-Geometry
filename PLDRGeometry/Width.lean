module

public import PLDRGeometry.Rows

@[expose] public section

/-! Width estimates using a symmetric projection law. The probability space can be
arbitrary. Only second moments, the range formula, and the two-site calibration
of the shared label enter the argument. -/
noncomputable section
open Finset MeasureTheory Filter Topology
namespace PLDR
variable {I J Ω : Type} [Fintype I] [Fintype J]

theorem width_lower [DecidableEq I] [Nonempty I] (X : I → J → ℝ)
    {w : ℝ} (pair : ∀ i j, Real.sqrt (distSq (X i) (X j)) ≤ w) :
    2 * energy X ≤ ((Fintype.card I : ℝ) - 1) * w^2 := by
  have e (i j : I) : distSq (X i) (X j) ≤ w^2 - (if j = i then w^2 else 0) := by
    by_cases hj : j = i
    · subst j; simp [distSq,sq]
    · simpa only [ite_eq_right hj,sub_zero] using (Real.sqrt_le_iff.mp (pair i j)).2
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => e i j
  rw [all_pairs] at he
  simp only [sum_sub_distrib, sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I : ℝ) by positivity)
  linarith

theorem range_bound (z : I → ℝ) (hi lo : I) :
    (z hi - z lo)^2 ≤ 2 * sq z := by
  classical
  by_cases he : hi = lo
  · rw [he,sub_self]; nlinarith [sq_nonneg z]
  have h : (∑ i ∈ ({hi,lo} : Finset I), z i ^ 2) ≤ sq z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => _root_.sq_nonneg _
  rw [sum_pair he] at h
  nlinarith [_root_.sq_nonneg (z hi + z lo)]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Jensen's bound by integrating the tangent inequality. No independence
of the row projections is required. -/
theorem range_moment (z : I → Ω → ℝ) (r : Ω → ℝ)
    (hr : Integrable r μ) (hz : ∀ i, Integrable (fun x => z i x ^ 2) μ)
    (realized : ∀ x, ∃ i j, r x = z i x - z j x) :
    (∫ x, r x ∂μ)^2 ≤ 2 * ∑ i, ∫ x, z i x ^ 2 ∂μ := by
  let m := ∫ x, r x ∂μ
  let f (i : I) (x : Ω) := z i x ^ 2
  have hi : Integrable (fun x => ∑ i, f i x) μ :=
    integrable_finsetSum _ fun i _ => hz i
  have hineq : (fun x => 2 * m * r x - m^2) ≤ (fun x => 2 * ∑ i, f i x) := by
    intro x
    obtain ⟨i,j,he⟩ := realized x
    have h := range_bound (fun k => z k x) i j
    change (z i x - z j x)^2 ≤ 2 * ∑ i, f i x at h
    dsimp only
    rw [← he] at h
    linarith [_root_.sq_nonneg (r x - m)]
  have hint := integral_mono ((hr.const_mul (2*m)).sub (integrable_const (m^2)))
    (hi.const_mul 2) hineq
  change (∫ x, 2 * m * r x - m^2 ∂μ) ≤ (∫ x, 2 * (∑ i, f i x) ∂μ) at hint
  rw [integral_sub (hr.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, integral_const_mul, integral_finsetSum _ (fun i _ => hz i)] at hint
  simp at hint
  unfold m at hint
  linarith

/-- The normalized mean width is sqrt(2π)/2 times the expected projection
range. For centered Gaussian projections the moment and realization
hypotheses follow from isotropy and finiteness of the point set. -/
theorem width_bounds [Nonempty I] (X : I → J → ℝ)
    (hd : 1 < (Fintype.card I : ℝ)) (z : I → Ω → ℝ) (r : Ω → ℝ)
    (hr : Integrable r μ) (hz : ∀ i, Integrable (fun x => z i x ^ 2) μ)
    (realized : ∀ x, ∃ i j, r x = z i x - z j x)
    (moment : ∀ i, (∫ x, z i x ^ 2 ∂μ) = sq (centerRows X i))
    {w : ℝ} (cal : w = Real.sqrt (2*Real.pi) / 2 * ∫ x, r x ∂μ)
    (pair : ∀ i j, Real.sqrt (distSq (X i) (X j)) ≤ w) :
    Real.sqrt (2 * energy X / (Fintype.card I - 1 : ℝ)) ≤ w ∧
      w ≤ Real.sqrt (Real.pi * energy X) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty I›
  have hw : 0 ≤ w := (Real.sqrt_nonneg _).trans (pair a a)
  refine ⟨Real.sqrt_le_iff.mpr ⟨hw, (div_le_iff₀ (by linarith)).mpr ?_⟩, ?_⟩
  · rw [mul_comm (w^2)]; exact width_lower X pair
  · have h := range_moment z r hr hz realized
    simp_rw [moment] at h
    change (∫ x, r x ∂μ)^2 ≤ 2 * energy X at h
    rw [Real.le_sqrt hw (mul_nonneg Real.pi_pos.le (energy_nonneg _)),cal,
      mul_pow,div_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

/-- Fixed cardinality is important in the reverse implication. -/
theorem collapse_iff {B : Type} {l : Filter B} {E w : B → ℝ}
    {d : ℝ} (hd : 1 < d) (he : ∀ i, 0 ≤ E i)
    (bounds : ∀ i, Real.sqrt (2 * E i / (d - 1)) ≤ w i ∧
      w i ≤ Real.sqrt (Real.pi * E i)) :
    Tendsto E l (𝓝 0) ↔ Tendsto w l (𝓝 0) := by
  constructor
  · intro h
    have lim : Tendsto (fun i => Real.sqrt (Real.pi * E i)) l (𝓝 0) := by
      simpa using (h.const_mul Real.pi).sqrt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun i => (Real.sqrt_nonneg _).trans (bounds i).1) (fun i => (bounds i).2)
  · intro h
    have lim : Tendsto (fun i => w i ^ 2 * (d-1) / 2) l (𝓝 0) := by
      simpa using (((h.pow 2).mul_const (d-1)).div_const 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim he ?_
    intro i
    have hi := (div_le_iff₀ (show 0 < d-1 by linarith)).mp
      (Real.sqrt_le_iff.mp (bounds i).1).2
    dsimp only
    linarith

end PLDR
