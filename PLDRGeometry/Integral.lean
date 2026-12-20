module

public import Mathlib

@[expose] public section

/-! Integral slice extraction and the dimension inequalities used in
the rectangular sieve. The probability estimates and sieve are separate. -/
namespace PLDR.Integral
open Finset Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def row (F : I → I → ℤ) (i : I) : ℤ := ∑ j, F i j

def lift (o : I) (F : I → I → ℤ) (i j : I) : ℤ :=
  F i j - (if j = o then row F i else 0) + (if i = o then row F j else 0)

theorem row_lift_zero (o : I) (F : I → I → ℤ)
    (h : ∑ i, row F i = 0) (i : I) : row (lift o F) i = 0 := by
  unfold row at h
  unfold row lift
  by_cases hi : i = o
  · simp [hi, sum_add_distrib, sum_sub_distrib, row, h]
  · simp [hi, sum_sub_distrib, row]

theorem lift_symmetrizes (o : I) (F : I → I → ℤ)
    (hs : ∀ i j, F i j = F j i) (i j : I) :
    lift o F i j + lift o F j i = 2 * F i j := by
  unfold lift
  rw [hs j i]
  ring

theorem integer_lift_slice (o : I) (F : I → I → ℤ)
    (hs : ∀ i j, F i j = F j i) (h : ∑ i, row F i = 0) (i j : I) :
    (((lift o F i j : ℚ) - (row (lift o F) i : ℚ) / Fintype.card I) +
      ((lift o F j i : ℚ) - (row (lift o F) j : ℚ) / Fintype.card I)) / 2 = F i j := by
  rw [row_lift_zero o F h, row_lift_zero o F h]
  have he : (lift o F i j : ℚ) + lift o F j i = 2 * (F i j : ℚ) := by
    exact_mod_cast lift_symmetrizes o F hs i j
  simp only [Int.cast_zero, zero_div, sub_zero, he]
  ring

theorem rectangular_slack (n q t u R h l τ : ℝ)
    (hn : 0 < n) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hs : n = t + u) (htau : 0 ≤ τ)
    (hh : n^2 * h ≤ R * ((1 - τ)*u*n + τ*u^2))
    (h1 : (q + 4)*n ≤ l*R) (h2 : n ≤ q*τ) :
    q*t + t*u + 4*t ≤ l*(R-h) := by
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  have a := mul_le_mul_of_nonneg_left hh hl
  have b := mul_le_mul_of_nonneg_right h1 (show 0 ≤ t*(n+τ*u) by positivity)
  have c := mul_le_mul_of_nonneg_right h2 (show 0 ≤ n*t*u by positivity)
  have d : 0 ≤ 4*n*t*τ*u := by positivity
  have e : n^2-((1-τ)*u*n+τ*u^2) = t*(n+τ*u) := by rw [hs];ring
  linarith only [a,b,c,d,congrArg (fun v : ℝ => l*R*v) e]

theorem two_stage_loss (m k q x y : ℝ) (hy : 0 ≤ y)
    (h1 : m*x - 5 ≤ k) (h2 : k*y - 5 ≤ q) :
    m*x*y - (5*y + 5) ≤ q := by
  linarith [mul_le_mul_of_nonneg_right h1 hy]

/-- The width-64 examples after Theorem C.2 use eight factors then two.
The ratio a/b gives the size threshold and t counts units of 10^(-8) in
the rounded fraction. Both floors exceed four and the cap is inactive. -/
theorem width64_split :
    let valid := fun (r m a b k q t : ℕ) =>
      m * r^8 / 64^8 = k + 4 ∧ k * r^2 / 64^2 = q + 4 ∧
      q < 64^10 ∧ b * 64^8 ≤ a * k ∧ b * 64^2 ≤ a * q ∧
      q * 64^10 < m * r^10 ∧
      10^15 * (m * r^10 - q * 64^10) < 5 * 64^20 ∧
      (2 * 10^8 * q + 64^10) / (2 * 64^10) = t
    valid 2080 438 64 65 545181359555049 575847811030020502 49946836 ∧
    valid 2079 440 1984 2079 545567887169816 575702121632996255 49934199 := by
  decide

/-- Given column embeddings and a Bezout identity, construct a right inverse. -/
theorem bezout_inverse {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] (M : Matrix I J ℤ) (P : K → Matrix J I ℤ) (c : K → ℤ)
    (h : (∑ k, c k * (M * P k).det) = 1) :
    M * (∑ k, c k • (P k * (M * P k).adjugate)) = 1 := by
  rw [Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, smul_smul]
  rw [← Finset.sum_smul, h, one_smul]

/-- Normalized codimension for large rank, assuming the combined corner and tuple bounds. -/
theorem high_gap (a b θ τ H D : ℝ) (hθ : θ = 1-a) (ht : 0 < τ)
    (hb : 0 ≤ b) (hs : b ≤ a) (hr : τ/3 ≤ θ)
    (h : H + D ≤ (1-τ)*b+τ*b^2+τ^2*b/6) :
    τ^2*b/8 ≤ a^2-H+(1-τ/8)*θ*b-D := by
  subst θ
  have ha := hb.trans hs
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ a+τ*b by positivity),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ τ*b by positivity)]

/-- Normalized codimension for small rank, assuming the three mass and cost bounds. -/
theorem low_gap (a b θ τ H D : ℝ) (hθ : θ = 1-a) (h0 : 0 < θ)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hr : θ ≤ τ/3)
    (hb : (1-τ^2/12)*H ≤ b) (hh : H ≤ (1-τ)*a+τ*a^2)
    (hd : D ≤ τ^2*(1-H)/18) :
    θ*τ/8 ≤ a^2-H+(1-τ/8)*θ*b-D := by
  have ha : 2/3 ≤ a := by linarith
  have hy : τ^2 ≤ τ := by nlinarith
  let u := (1-τ)*a+τ*a^2
  have he : 1-u=θ*(1+τ*a) := by unfold u; rw [hθ]; ring
  have hu : u ≤ 1 := by
    have : 0 ≤ a := by linarith
    linarith [show 0 ≤ θ*(1+τ*a) by positivity]
  have hw : 1-u ≤ 2*θ := by
    have : τ*a ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h0.le]
  have hcoef : 0 ≤ 1-θ-τ^2/18 := by linarith
  have hx : (1-τ/8)*(1-τ^2/12)*H ≥ H-τ/8-τ^2/12 := by
    have htiny : 0 ≤ τ/8+τ^2/12-τ^3/96 := by
      nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg τ)]
    linarith only [mul_le_mul_of_nonneg_left (hh.trans hu) htiny, show 0 ≤ τ^3 by positivity]
  have hz : a^2-u+θ*u=τ*θ*a^2 := by unfold u; rw [hθ]; ring
  have hmin : (4:ℝ)/9 ≤ a^2 := by nlinarith
  change H ≤ u at hh
  have bound1 : θ*(H-τ/8-τ^2/12) ≤ (1-τ/8)*θ*b := by
    have step := mul_le_mul_of_nonneg_left hb (show 0 ≤ (1-τ/8)*θ from mul_nonneg (by linarith) h0.le)
    linarith only [step, mul_le_mul_of_nonneg_left hx h0.le]
  have bound2 : a^2-u+θ*u-τ^2*(1-u)/18 ≤ a^2-H+θ*H-D := by
    linarith only [hd, mul_nonneg hcoef (sub_nonneg.mpr hh)]
  have bound3 : θ*τ*4/9 ≤ a^2-u+θ*u := by
    rw [hz]
    linarith only [mul_le_mul_of_nonneg_left hmin (show 0 ≤ τ*θ by positivity)]
  have bound4 : τ^2*(1-u) ≤ 2*τ*θ := by
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg τ), mul_le_mul_of_nonneg_left hy h0.le]
  have bound5 := mul_le_mul_of_nonneg_left hy h0.le
  linear_combination bound1 + bound2 + bound3 + bound4 / 18 + bound5 / 12

/-- Rational cutoffs for the finite scan, after clearing denominators. -/
theorem grid_cuts :
    1512*14^180*10^4 < (15:ℕ)^180*3^4 ∧
    1512*10^12*20^4 < (19:ℕ)^16 ∧ 11*(2:ℕ)^11 < 22529 := by norm_num

-- The summation over the intermediate rows is inside a single multiplier.
theorem compose_entry {I J K O : Type} [Fintype I] [Fintype J] [Fintype K]
    (B : Matrix K I ℤ) (D : K → Matrix O J ℤ)
    (F : Matrix I I ℤ) (G : Matrix J J ℤ) (u : O) (i : I) (j : J) :
    (∑ x, ∑ y, (∑ b, B b x * D b u y) * (F x i * G y j)) =
    ∑ b, (B * F) b i * (D b * G) u j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b x => ∑ y, B b x * F x i * (D b u y * G y j))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring

end PLDR.Integral
