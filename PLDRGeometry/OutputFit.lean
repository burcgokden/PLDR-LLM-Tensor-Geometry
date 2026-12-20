module

public import PLDRGeometry.Rows

@[expose] public section

/- Finite calculations for a unit input direction and a constant output.
   Indices X, I and O denote input coordinates, calls and output coordinates.
   The derivatives themselves are supplied arrays of real numbers. -/
noncomputable section
open Finset
namespace PLDR.OutputFit

variable {X I O : Type} [Fintype X] [Fintype I] [Fintype O]

def projected (j w : X → ℝ) : ℝ := ∑ a, j a * w a

/-- Rows index the output coordinates of a call or a stack of calls. -/
def retention? (J : O → X → ℝ) (w : X → ℝ) : Option ℝ :=
  if 0 < frobSq J then some (sq (fun i => projected (J i) w) / frobSq J)
  else none

theorem retention_boundary (J : O → X → ℝ) (w : X → ℝ) :
    (retention? J w = none ↔ J = 0) ∧
    (retention? J w = some 0 ↔ J ≠ 0 ∧ (fun i => projected (J i) w) = 0) := by
  have z {A : Type} [Fintype A] (x : A → ℝ) : sq x = 0 ↔ x = 0 := by
    rw [sq, sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity), funext_iff]
    simp
  have hz : frobSq J = 0 ↔ J = 0 := by
    rw [frobSq, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), funext_iff]
    simp only [mem_univ, forall_const, z, Pi.zero_apply]
  by_cases h : J = 0
  · unfold retention?
    rw [hz.mpr h]
    simp [h]
  · have hnn : 0 ≤ frobSq J := sum_nonneg fun _ _ => sq_nonneg _
    have hp := lt_of_le_of_ne hnn (Ne.symm (mt hz.mp h))
    simp [retention?, hp, h, div_eq_zero_iff, hp.ne', z]

theorem residual (j w : X → ℝ) (hw : sq w = 1) (y : ℝ) :
    (∑ a, (j a - y * w a)^2) =
      sq j - (projected j w)^2 + (projected j w - y)^2 := by
  have e (a : X) : (j a - y * w a)^2 =
      j a ^ 2 - (2 * y) * (j a * w a) + y^2 * w a ^ 2 := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  change sq j - 2 * y * projected j w + y^2 * sq w = _
  rw [hw]
  ring

/-- Numerator of the gain over predicting zero, with one real multiplier per call.
Use the same output coordinates for the native and predicted responses. -/
theorem scaled_loss_gain
    (s : I → ℝ) (q y : I → O → ℝ) :
    (∑ i, ∑ o, (q i o)^2) - (∑ i, ∑ o, (q i o - s i * y i o)^2) =
      ∑ i, (2*s i * (∑ o, q i o*y i o) - (s i)^2 * (∑ o, (y i o)^2)) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun o _ => by ring

theorem constant_output [Nonempty I] (q : I → ℝ) (y : ℝ) :
    (∑ i, (q i - y)^2) =
      sq (center q) + (Fintype.card I : ℝ) * (mean q - y)^2 := by
  have e (i : I) : (q i - y)^2 =
      center q i ^ 2 + 2 * (mean q - y) * center q i + (mean q - y)^2 := by
    unfold center
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_center, mul_zero,
    add_zero, sum_const, card_univ, nsmul_eq_mul, sq]

theorem pooled_loss [Nonempty I] (J : O → I → X → ℝ) (w : X → ℝ)
    (hw : sq w = 1) (y : O → ℝ) :
    (∑ o, ∑ i, ∑ a, (J o i a - y o * w a)^2) =
    ∑ o, ((∑ i, sq (J o i)) - sq (fun i => projected (J o i) w)
      + sq (center (fun i => projected (J o i) w))
      + (Fintype.card I : ℝ) * (mean (fun i => projected (J o i) w) - y o)^2) := by
  refine sum_congr rfl (fun o _ => ?_)
  simp_rw [residual _ w hw (y o)]
  rw [sum_add_distrib, sum_sub_distrib, constant_output (fun i => projected (J o i) w) (y o)]
  unfold sq
  rw [add_assoc]

theorem sensitivity {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F) (K : F →L[ℝ] G) (q : E) (a : ℝ) (ha : 0 < a) :
    ‖K (B q)‖ / a ≤ ‖B‖ * (‖q‖ * ‖K‖ / a) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ha.le
  calc
    _ ≤ ‖K‖ * ‖B q‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (‖B‖ * ‖q‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

variable [Nonempty I]

/-- Center integer multiples before division to keep exact score numerators. -/
theorem score_numerators (s : I → ℝ) :
    (∑ i, ((Fintype.card I : ℝ) * s i - ∑ j, s j)^2) =
    (Fintype.card I : ℝ)^2 * sq (center s) := by
  have hk : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have h (i : I) : (Fintype.card I : ℝ) * s i - ∑ j, s j =
      (Fintype.card I : ℝ) * center s i := by
    unfold center mean
    rw [mul_sub, mul_div_cancel₀ _ hk]
  simp_rw [h, mul_pow, ← mul_sum, sq]

/-- Ordered differences give twice the unordered sum for a centered score. -/
theorem score_pairs (s : I → ℝ) (d : ℝ) (hd : 0 < d) :
    sq (center s) / (d * Fintype.card I) =
      (∑ i, ∑ j, (s i - s j)^2) / (2 * d * (Fintype.card I : ℝ)^2) := by
  have hk : (0 : ℝ) < Fintype.card I := by positivity
  rw [scalar_pairs s]
  field_simp

/-- Decompose the loss of an arbitrary common map in one output basis. -/
theorem fixed_map_loss (J : O → X → I → ℝ) (A : O → X → ℝ) :
    (∑ o, ∑ a, ∑ i, (J o a i - A o a)^2) =
      ∑ o, ∑ a, (sq (center (J o a)) +
        (Fintype.card I : ℝ) * (mean (J o a) - A o a)^2) := by
  exact sum_congr rfl fun o _ =>
    sum_congr rfl fun a _ => constant_output (J o a) (A o a)

/-- A paired difference on a common finite panel with supplied weights. -/
theorem paired_risk {I : Type} [Fintype I] (w r s : I → ℝ) :
    (∑ i, w i * (r i)^2) - (∑ i, w i * (s i)^2) =
      ∑ i, w i * ((r i - s i) * (r i + s i)) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Rescale every penalized column without changing predictions or ridge cost. -/
theorem unscaled_ridge {I J : Type} [Fintype I] [Fintype J]
    (w y offset : I → ℝ) (x : I → J → ℝ) (b d : J → ℝ) (lam : ℝ)
    (hd : ∀ j, 0 < d j) :
    (∑ i, w i * (offset i + (∑ j, (x i j / d j) * (d j * b j)) - y i)^2)
      + lam * (∑ j, (d j * b j)^2) =
    (∑ i, w i * (offset i + (∑ j, x i j * b j) - y i)^2)
      + lam * (∑ j, (d j)^2 * (b j)^2) := by
  have h (i : I) (j : J) : x i j / d j * (d j * b j) = x i j * b j := by
    rw [← mul_assoc, div_mul_cancel₀ _ (hd j).ne']
  simp_rw [h, mul_pow]

/-- An exact minimizer survives every sound lower bound on paired losses. -/
theorem minimizer_survives {K : Type} (risk : K → ℝ) (lo : K → K → ℝ)
    (sound : ∀ j k, lo j k ≤ risk j - risk k)
    (a : K) (best : ∀ k, risk a ≤ risk k) : ∀ k, lo a k ≤ 0 :=
  fun k => (sound a k).trans (sub_nonpos.mpr (best k))

/-- Gain lost by using v instead of the signed optimum c/p. -/
theorem scale_square (c p v : ℝ) (hp : 0 < p) :
    c^2/p - (2*v*c-v^2*p) = p*(c/p-v)^2 := by
  field_simp
  ring

/-- Negative gain against zero for a prediction with positive energy p.
The inner product c and total native energy e are unnormalized. -/
theorem gain_negative_iff (c p e : ℝ) (hp : 0 < p) (he : 0 < e) :
    (2*c-p)/e < 0 ↔ c/p < 1/2 := by
  rw [div_lt_iff₀ he, zero_mul, div_lt_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- A positive multiplier improves on zero exactly below twice the signed optimum. -/
theorem scaled_gain_pos_iff (s c p e : ℝ) (hs : 0 < s) (hp : 0 < p) (he : 0 < e) :
    0 < (2*s*c-s^2*p)/e ↔ s/2 < c/p := by
  rw [lt_div_iff₀ he, zero_mul, lt_div_iff₀ hp,
      show 2*s*c-s^2*p = s*(2*c-s*p) by ring, mul_pos_iff_of_pos_left hs]
  constructor <;> intro h <;> linarith

/-- The scale satisfies L*s^2 = a. The comparison includes exact ties. -/
theorem sqrt_gain_sign (s c p e L a : ℝ) (hs : 0 < s) (hc : 0 < c)
    (hp : 0 < p) (he : 0 < e) (hL : 0 < L) (hscale : L*s^2 = a) :
    Real.sign ((2*s*c - s^2*p)/e) = Real.sign (4*L*c^2 - a*p^2) := by
  have scale (u v : ℝ) (hu : 0 < u) : Real.sign (u*v) = Real.sign v := by
    have hn : u*v < 0 ↔ v < 0 := by
      have h : u*v < u*0 ↔ v < 0 := mul_lt_mul_iff_of_pos_left hu
      simpa only [mul_zero] using h
    simp only [Real.sign, hn, mul_pos_iff_of_pos_left hu]
  have hd : 0 < e*L*(2*c+s*p) := by positivity
  have h : (e*L*(2*c+s*p)) * ((2*s*c - s^2*p)/e) = s * (4*L*c^2 - a*p^2) := by
    rw [← hscale]
    field_simp
    ring
  rw [← scale _ _ hd, h, scale _ _ hs]

/-- A supplied minimizer determines the open interval for simultaneous gain. -/
theorem all_scaled_gain_pos_iff {H : Type} (c p e : H → ℝ) (k : H) (s : ℝ)
    (hs : 0 < s) (hp : ∀ i, 0 < p i) (he : ∀ i, 0 < e i)
    (hk : ∀ i, c k / p k ≤ c i / p i) :
    (∀ i, 0 < (2*s*c i - s^2*p i) / e i) ↔ s < 2 * (c k / p k) := by
  have crit (i : H) := scaled_gain_pos_iff s (c i) (p i) (e i) hs (hp i) (he i)
  simp_rw [crit]
  rw [← div_lt_iff₀' (show (0 : ℝ) < 2 by norm_num)]
  exact ⟨fun h => h k, fun h i => h.trans_le (hk i)⟩

/-- Difference of optimal gains before dividing by total native energy. -/
theorem scale_variance {ι : Type} [Fintype ι] (c p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ht : 0 < ∑ i, p i) :
    (∑ i, (c i)^2 / p i) - (∑ i, c i)^2 / (∑ i, p i) =
      ∑ i, p i * (c i / p i - (∑ j, c j) / (∑ j, p j))^2 := by
  let b := (∑ i, c i) / (∑ i, p i)
  have split (i : ι) := (scale_square (c i) (p i) b (hp i)).symm
  change _ = ∑ i, p i * (c i / p i - b)^2
  simp_rw [split, sum_sub_distrib, ← mul_sum]
  unfold b
  field_simp
  ring

/-- A nonnegative scale cannot gain more than the squared positive part over p. -/
theorem scale_nonneg (c p v : ℝ) (hp : 0 < p) (hv : 0 ≤ v) :
    2*v*c-v^2*p ≤ (max c 0)^2 / p := by
  rcases le_total c 0 with h|h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
          (by positivity))
  · rw [max_eq_left h]
    exact sub_nonneg.mp ((scale_square c p v hp).symm ▸
        (show 0 ≤ p * (c/p-v)^2 by positivity) : 0 ≤ c^2/p - (2*v*c-v^2*p))

/-- The retained source multiplicities have unit mass after normalization. -/
theorem prompt_mass {ι : Type} [Fintype ι] (m : ι → ℝ) (ht : 0 < ∑ i, m i) :
    (∑ i, m i / (∑ j, m j)) = 1 := by
  rw [← sum_div, div_self ht.ne']

-- The score of the correction at a fixed preactivation, before the decoder.
theorem entry_score {I K : Type} [Fintype I] [Fintype K]
    (u : I → ℝ) (v : K → ℝ) (j : ℝ) :
    (∑ k, ∑ i, (u i * v k * j)^2) = (∑ i, (u i)^2) * j^2 * ∑ k, (v k)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Changing the direction by at most ε changes the squared output of a
contraction by at most ε(2+ε) when the reference direction is a unit vector. -/
theorem retained_energy_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x y : E) (ε : ℝ)
    (hL : ‖L‖ ≤ 1) (hy : ‖y‖ = 1) (hxy : ‖x - y‖ ≤ ε) :
    |‖L x‖^2 - ‖L y‖^2| ≤ ε * (2 + ε) := by
  have hc (z : E) : ‖L z‖ ≤ ‖z‖ :=
    (L.le_opNorm z).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg z)).trans
      (by rw [one_mul]))
  have h : |‖L x‖ - ‖L y‖| ≤ ε := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact (hc _).trans hxy
  have hs : ‖L x‖ + ‖L y‖ ≤ 2 + ε := by
    linarith [le_abs_self (‖L x‖ - ‖L y‖), hc y]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      mul_comm]
  exact mul_le_mul h hs (by positivity) ((abs_nonneg _).trans h)

section FitDistance
variable {J : Type} [Fintype J]

/-- Squared discrepancy between a scaled array and either orientation of a unit array. -/
theorem fit_signed_sq (X L : J → ℝ) (b r s : ℝ) (hb : 0 < b)
    (hr : r^2 = sq L) (hr0 : 0 < r) (hs : s^2 = 1) :
    b^2*r * sq (fun i => X i/b - s*L i/r) =
      (sq X+b^2)*r - 2*b*s*(∑ i, X i*L i) := by
  have he (i : J) : b^2*r * (X i/b - s*L i/r)^2 =
      (X i)^2*r + b^2/r*(L i)^2 - 2*b*s*(X i*L i) := by
    rw [sub_sq, div_pow (s * L i), mul_pow s, hs]
    field_simp
    ring
  unfold sq at hr ⊢
  rw [mul_sum]
  simp only [he, sum_sub_distrib, sum_add_distrib]
  rw [← sum_mul, ← mul_sum, ← mul_sum, ← hr]
  field_simp

/-- Remove the square root in the strict proximity test, given a positive bracket.
The finite coordinate arrays are inputs. Decoding their stored entries is external. -/
theorem fit_distance_iff (X L : J → ℝ) (b e : ℝ) (hb : 0 < b)
    (hL : 0 < sq L) (ha : 0 < sq X + (1-e^2)*b^2) :
    let r := Real.sqrt (sq L)
    min (sq (fun i => X i/b - 1*L i/r))
        (sq (fun i => X i/b - (-1)*L i/r)) < e^2 ↔
    sq L * (sq X + (1-e^2)*b^2)^2 < 4*b^2*(∑ i, X i*L i)^2 := by
  let r := Real.sqrt (sq L)
  have hr : r^2 = sq L := Real.sq_sqrt hL.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hL
  have hmul : 0 < b^2*r := by positivity
  have hpos : 0 < r*(sq X + (1-e^2)*b^2) := mul_pos hr0 ha
  have hg : sq L * (sq X + (1-e^2)*b^2)^2 =
      (r*(sq X + (1-e^2)*b^2))^2 := by rw [mul_pow, hr]
  dsimp only
  rw [hg, show 4*b^2*(∑ i, X i*L i)^2 = (2*b*(∑ i, X i*L i))^2 by ring,
      sq_lt_sq, abs_of_pos hpos, lt_abs, min_lt_iff]
  apply or_congr
  · rw [← mul_lt_mul_iff_of_pos_left hmul, fit_signed_sq X L b r 1 hb hr hr0 (by norm_num)]
    constructor <;> intro h <;> linarith only [h]
  · rw [← mul_lt_mul_iff_of_pos_left hmul, fit_signed_sq X L b r (-1) hb hr hr0 (by norm_num)]
    constructor <;> intro h <;> linarith only [h]

end FitDistance

end PLDR.OutputFit
