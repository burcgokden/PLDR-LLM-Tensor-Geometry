module

public import PLDRGeometry.Rows

@[expose] public section

/-! Quantitative propagation through LayerNorm and through a shared row map.
The final estimates use the placement transport law of the Euclidean paper. -/
noncomputable section
open Finset
namespace PLDR
variable {I : Type} [Fintype I] [Nonempty I]

/-- A finite difference proof, avoiding differentiation at the zero vector. -/
theorem radial_difference {ε : ℝ} (he : 0 < ε) (x y : I → ℝ) :
    let a := denom ε x
    let b := denom ε y
    distSq x y - a*b * distSq (radial ε x) (radial ε y) =
      (Fintype.card I : ℝ) * (a-b)^2 * (1 + ε/(a*b)) := by
  let a := denom ε x
  let b := denom ε y
  let n : ℝ := Fintype.card I
  have ha : 0 < a := denom_pos he _
  have hb : 0 < b := denom_pos he _
  have hn : 0 < n := by unfold n; positivity
  have hx : sq x = n * (a^2 - ε) := by
    dsimp [a,n]; rw [denom_sq he, add_sub_cancel_right, mul_div_cancel₀ _ hn.ne']
  have hy : sq y = n * (b^2 - ε) := by
    dsimp [b,n]; rw [denom_sq he, add_sub_cancel_right, mul_div_cancel₀ _ hn.ne']
  have e : a*b * distSq x y - (a*b)^2 * distSq (radial ε x) (radial ε y) =
      (a*b-b^2)*sq x + (a*b-a^2)*sq y := by
    unfold distSq sq
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change a*b * (x i - y i)^2 - (a*b)^2 * (x i/a-y i/b)^2 = _
    field_simp
    ring
  rw [hx,hy] at e
  change distSq x y - a*b * distSq (radial ε x) (radial ε y) =
    n * (a-b)^2 * (1 + ε/(a*b))
  have hpos := (mul_pos ha hb).ne'
  have cancel : a*b * (1 + ε/(a*b)) = a*b + ε := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hpos]
  apply mul_left_cancel₀ hpos
  rw [mul_left_comm (a*b) (n * (a-b)^2), cancel]
  linarith only [e]

theorem radial_weighted {ε : ℝ} (he : 0 < ε) (x y : I → ℝ) :
    denom ε x * denom ε y * distSq (radial ε x) (radial ε y) ≤ distSq x y := by
  have ha := denom_pos he x
  have hb := denom_pos he y
  apply sub_nonneg.mp
  rw [radial_difference he]
  positivity

theorem denom_product {ε : ℝ} (he : 0 < ε) (x y : I → ℝ) :
    ε ≤ denom ε x * denom ε y := by
  have h (z : I → ℝ) : ε ≤ denom ε z ^ 2 := by
    rw [denom_sq he]
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (by positivity))
  nlinarith [mul_le_mul (h x) (h y) he.le (_root_.sq_nonneg _),
    mul_pos (denom_pos he x) (denom_pos he y)]

theorem radial_bound {ε : ℝ} (he : 0 < ε) (x y : I → ℝ) :
    ε * distSq (radial ε x) (radial ε y) ≤ distSq x y :=
  le_trans (mul_le_mul_of_nonneg_right (denom_product he x y) (sq_nonneg _))
    (radial_weighted he x y)

omit [Nonempty I] in
theorem gain_bound (ε : ℝ) {g : ℝ} (γ β x y : I → ℝ)
    (hg : ∀ i, |γ i| ≤ g) :
    distSq (normalize ε γ β x) (normalize ε γ β y) ≤
      g^2 * distSq (radial ε (center x)) (radial ε (center y)) := by
  let u := radial ε (center x)
  let v := radial ε (center y)
  unfold distSq sq
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  change (γ i * u i + β i - (γ i * v i + β i))^2 ≤ _
  rw [add_sub_add_right_eq_sub, ← mul_sub, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (_root_.sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg i) 2

theorem normalize_bound {ε g : ℝ} (he : 0 < ε) (γ β x y : I → ℝ)
    (hg : ∀ i, |γ i| ≤ g) :
    distSq (normalize ε γ β x) (normalize ε γ β y) ≤
      g^2 / ε * distSq (center x) (center y) := by
  let u := radial ε (center x)
  let v := radial ε (center y)
  calc
    _ ≤ g^2 * distSq u v := gain_bound ε γ β x y hg
    _ = g^2 / ε * (ε * distSq u v) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (radial_bound he _ _) (by positivity)

/-- Keep the two observed denominators in every unordered pair. -/
theorem weighted_sensitivity [LinearOrder I] {ε L g : ℝ} (he : 0 < ε)
    (D : I → I → ℝ) (γ β : I → ℝ) (hg : ∀ i, |γ i| ≤ g)
    (φ : (I → ℝ) → I → ℝ)
    (hlip : ∀ i j, distSq (φ (normalized ε γ β D i)) (φ (normalized ε γ β D j)) ≤
      L^2 * distSq (normalized ε γ β D i) (normalized ε γ β D j)) :
    let X := rowCenter D
    let a := denom ε ∘ X
    let bound := L^2 * g^2 / (Fintype.card I : ℝ) *
      ∑ i, ∑ j ∈ univ.filter (i < ·), distSq (X i) (X j) / (a i * a j)
    let U := normalized ε γ β D
    energy (φ ∘ U) ≤ L^2 * energy U ∧
      L^2 * energy U ≤ bound ∧
      bound ≤ L^2 * g^2 / (4*ε) * energy (rowCenter (delta D)) := by
  let X := rowCenter D
  let a := denom ε ∘ X
  let w := fun i j => distSq (X i) (X j) / (a i * a j)
  let U := normalized ε γ β D
  have pair (i j : I) : distSq (U i) (U j) ≤ g^2 * w i j := by
    refine (gain_bound ε γ β (D i) (D j) hg).trans ?_
    apply mul_le_mul_of_nonneg_left _ (_root_.sq_nonneg _)
    exact (le_div_iff₀' (mul_pos (denom_pos he _) (denom_pos he _))).mpr
      (radial_weighted he (X i) (X j))
  have npos : 0 < (Fintype.card I : ℝ) := by positivity
  refine ⟨energy_scale U (φ ∘ U) (L^2) hlip, ?_, ?_⟩
  · rw [pair_energy U, mul_div_assoc']
    have hsum := sum_le_sum (s := (univ : Finset I)) fun i _ =>
      sum_le_sum (s := univ.filter (i < ·)) fun j _ => pair i j
    simp only [← mul_sum] at hsum
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
      (_root_.sq_nonneg L)) npos.le).trans_eq ?_
    dsimp [w,a,X]
    ring
  · have hsum : (∑ i, ∑ j ∈ univ.filter (i < ·), w i j) ≤
        (∑ i, ∑ j ∈ univ.filter (i < ·), distSq (X i) (X j)) / ε := by
      simp only [Finset.sum_div]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        div_le_div_of_nonneg_left (sq_nonneg _) he (denom_product he _ _)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity :
      0 ≤ L^2 * g^2 / (Fintype.card I : ℝ))).trans_eq ?_
    have h := pair_energy X
    rw [show energy X = _ from gram_energy D] at h
    rw [show energy (rowCenter (delta D)) =
        4 * ((∑ i, ∑ j ∈ univ.filter (i < ·), distSq (X i) (X j)) /
        (Fintype.card I : ℝ)) by linarith]
    ring

/-- The gain bound g may be chosen as the maximum absolute coordinate. -/
theorem sensitivity {ε L g : ℝ} (he : 0 < ε) (hL : 0 ≤ L) (hg0 : 0 ≤ g)
    (D : I → I → ℝ) (γ β : I → ℝ) (hg : ∀ i, |γ i| ≤ g)
    (φ : (I → ℝ) → I → ℝ)
    (hlip : ∀ i j, distSq (φ (normalized ε γ β D i)) (φ (normalized ε γ β D j)) ≤
      L^2 * distSq (normalized ε γ β D i) (normalized ε γ β D j)) :
    let U := normalized ε γ β D
    Real.sqrt (energy (φ ∘ U)) ≤ L * Real.sqrt (energy U) ∧
    L * Real.sqrt (energy U) ≤ L*g/(2*Real.sqrt ε) *
      Real.sqrt (energy (rowCenter (delta D))) := by
  let U := normalized ε γ β D
  have h₁ := energy_scale U (φ ∘ U) (L^2) hlip
  have h₂ : energy U ≤ g^2 / ε * energy (rowCenter D) :=
    energy_scale _ _ _ fun i j => normalize_bound he γ β (D i) (D j) hg
  rw [gram_energy] at h₂
  constructor
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [mul_pow,Real.sq_sqrt (energy_nonneg _)]; exact h₁⟩
  · calc
      _ ≤ L * Real.sqrt (g^2 / ε * (energy (rowCenter (delta D)) / 4)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) hL
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hg0,
          Real.sqrt_div (energy_nonneg _), show Real.sqrt 4 = 2 by norm_num]
        ring

omit [Nonempty I] in
theorem center_sub (x y : I → ℝ) (i : I) :
    center (fun a => x a - y a) i = center x i - center y i := by
  simp only [center,mean,sum_sub_distrib,sub_div]
  ring

/-- Nonnegative prices for a fixed nonzero tensor. The hypotheses describe
translation invariance, normalization and the external one-leg transport estimate. -/
structure PlacementLaw (b : I → ℝ) (H : (I → I → ℝ) → ℝ) : Prop where
  center_inv : ∀ X, H (centerRows X) = H X
  move : ∀ X Y, |H X - H Y| ≤ ∑ i, b i * Real.sqrt (distSq (X i) (Y i))
  at_zero : H (fun _ _ => 0) = 0
  nonneg : ∀ X, 0 ≤ H X

omit [Nonempty I] in
theorem transport {b : I → ℝ} {H : (I → I → ℝ) → ℝ}
    (p : PlacementLaw b H) (X Y : I → I → ℝ) :
    |H X - H Y| ≤ Real.sqrt (sq b) *
      Real.sqrt (energy (fun i j => X i j - Y i j)) := by
  have h := p.move (centerRows X) (centerRows Y)
  rw [p.center_inv, p.center_inv] at h
  refine h.trans ?_
  let f := fun i => Real.sqrt (distSq (centerRows X i) (centerRows Y i))
  have hf : ∑ i, f i ^ 2 = energy (fun i j => X i j - Y i j) := by
    unfold energy frobSq
    apply sum_congr rfl
    intro i _
    unfold f distSq
    rw [Real.sq_sqrt (sq_nonneg _)]
    simp only [sq,centerRows,center_sub]
  rw [← hf]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ b f

omit [Nonempty I] in
theorem price_energy {b : I → ℝ} {H : (I → I → ℝ) → ℝ}
    (p : PlacementLaw b H) (X : I → I → ℝ) :
    0 ≤ H X ∧ H X ≤ Real.sqrt (sq b) * Real.sqrt (energy X) := by
  have h := transport p X (fun _ _ => 0)
  simp only [p.at_zero, sub_zero, abs_of_nonneg (p.nonneg X)] at h
  exact ⟨p.nonneg X,h⟩

end PLDR
