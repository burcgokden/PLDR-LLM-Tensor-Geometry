module

public import PLDRGeometry.Gram

@[expose] public section

/-! Row scatter, double centering, and the error of a fixed cache. -/
noncomputable section
open Finset
namespace PLDR

variable {I J : Type} [Fintype I] [Fintype J]

def centerRows (X : I → J → ℝ) (i : I) (j : J) := center (fun a => X a j) i
def rowCenter (X : I → J → ℝ) (i : I) := center (X i)
def frobSq (X : I → J → ℝ) := ∑ i, sq (X i)
def energy (X : I → J → ℝ) := frobSq (centerRows X)

theorem energy_nonneg (X : I → J → ℝ) : 0 ≤ energy X :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem scalar_pairs [Nonempty I] (x : I → ℝ) :
    ∑ i, ∑ j, (x i - x j)^2 = 2 * Fintype.card I * sq (center x) := by
  have he (i j : I) : (x i - x j)^2 =
      center x i ^ 2 + center x j ^ 2 - 2 * center x i * center x j := by
    unfold center
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, sum_center, mul_zero, sub_zero, sq]
  ring

/-- Ordered pairs include the zero diagonal. -/
theorem all_pairs [Nonempty I] (X : I → J → ℝ) :
    ∑ i, ∑ j, distSq (X i) (X j) = 2 * Fintype.card I * energy X := by
  unfold distSq sq
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [show ∀ k, ∑ i, ∑ j, (X i k - X j k)^2 =
      2 * Fintype.card I * sq (center fun a => X a k) from
    fun k => scalar_pairs (fun a => X a k)]
  rw [← mul_sum]
  unfold energy frobSq sq centerRows
  rw [sum_comm (s := (univ : Finset I))]

omit [Fintype J] in
theorem unordered [LinearOrder I] (f : I → I → ℝ)
    (sym : ∀ i j, f i j = f j i) (zero : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ univ.filter (i < ·), f i j := by
  let g (i j : I) := if i < j then f i j else 0
  have he (i j) : f i j = g i j + g j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [g,h,not_lt_of_ge h.le]
    · subst j; simp [g,zero]
    · simp [g,h,not_lt_of_ge h.le,sym j i]
  simp only [sum_filter, two_mul]
  change _ = (∑ i, ∑ j, g i j) + ∑ i, ∑ j, g i j
  calc
    _ = ∑ i, ∑ j, (g i j + g j i) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => g j i)]

theorem pair_energy [LinearOrder I] [Nonempty I] (X : I → J → ℝ) :
    energy X = (∑ i, ∑ j ∈ univ.filter (i < ·), distSq (X i) (X j)) /
      (Fintype.card I : ℝ) := by
  have h := all_pairs X
  rw [unordered (fun i j => distSq (X i) (X j))] at h
  · apply (eq_div_iff (by positivity : (Fintype.card I : ℝ) ≠ 0)).mpr
    linarith
  · intro i j
    exact sum_congr rfl fun k _ => by ring
  · intro i
    simp [distSq,sq]

theorem energy_scale [Nonempty I] (X Y : I → J → ℝ) (t : ℝ)
    (h : ∀ i j, distSq (Y i) (Y j) ≤ t * distSq (X i) (X j)) :
    energy Y ≤ t * energy X := by
  have hcard : 0 < 2 * (Fintype.card I : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hcard
  rw [← all_pairs, mul_left_comm, ← all_pairs]
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

theorem right_center (D : I → I → ℝ) (i j : I) :
    rowCenter D i j =
      (center (diag D) j - rowCenter (delta D) i j) / 2 := by
  have h (i : I) : mean (delta D i) =
      D i i + mean (diag D) - 2 * mean (D i) := by
    have : Nonempty I := ⟨i⟩
    have hp : (Fintype.card I : ℝ) ≠ 0 := by positivity
    simp only [mean, diag, delta, sum_sub_distrib, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, ← mul_sum]
    field_simp
  unfold rowCenter center
  rw [h]
  unfold delta diag
  ring

theorem double_center (D : I → I → ℝ) (i j : I) :
    centerRows (rowCenter D) i j = -centerRows (rowCenter (delta D)) i j / 2 := by
  have : Nonempty I := ⟨i⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [centerRows,center,mean,right_center D, ← sum_div,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem gram_energy (D : I → I → ℝ) :
    energy (rowCenter D) = energy (rowCenter (delta D)) / 4 := by
  unfold energy frobSq sq
  simp only [double_center D, div_pow, neg_sq, ← sum_div]
  norm_num

/-- A coordinate version of the weighted risk identity. -/
theorem scalar_risk (w x : I → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    (∑ i, w i * (x i - c)^2) =
      (∑ i, ∑ j, w i * w j * (x i - x j)^2) / 2 + ((∑ i, w i * x i) - c)^2 := by
  let m := ∑ i, w i * x i
  let q := ∑ i, w i * x i ^ 2
  have hp (c : ℝ) : (∑ i, w i * (x i - c)^2) = q - 2 * c * m + c^2 := by
    have e (i) : w i * (x i - c)^2 = w i * x i^2 - 2*c*(w i*x i) + c^2 * w i := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw, mul_one, m,q]
  have p (i : I) : (∑ j, w i * w j * (x i - x j)^2) =
      w i*q - 2*m*(w i*x i) + w i*x i^2 := by
    calc
      _ = w i * ∑ j, w j * (x j - x i)^2 := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hp]; ring
  rw [hp]
  simp only [p, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw]
  change q - 2*c*m + c^2 = (1*q - 2*m*m + q)/2 + (m-c)^2
  ring

theorem cache_risk (w : I → ℝ) (hw : ∑ i, w i = 1) (G : I → J → ℝ) (c : J → ℝ) :
    (∑ i, w i * distSq (G i) c) =
      (∑ i, ∑ j, w i * w j * distSq (G i) (G j)) / 2 +
        distSq (fun k => ∑ i, w i * G i k) c := by
  unfold distSq sq
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs =>
    lhs
    lhs
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (f := fun i k => ∑ j, w i * w j * (G i k - G j k)^2), sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => scalar_risk w (fun i => G i k) hw (c k)

end PLDR
