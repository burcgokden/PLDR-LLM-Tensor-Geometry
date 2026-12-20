module

public import PLDRGeometry.Typical
public import PLDRGeometry.Rows

@[expose] public section

/-! Normalized singular coordinates for the dense score tensor. A row
collects all entries with the same first feature word. -/
noncomputable section
open Finset PLDR.Wires
namespace PLDR.Coding
variable {I J : Type} [Fintype I] [Fintype J]

def dotF (X Y : I → J → ℝ) := ∑ i, ∑ j, X i j * Y i j
def errSq (X Y : I → J → ℝ) := ∑ i, distSq (X i) (Y i)
def scale (v : I → ℝ) (X : I → J → ℝ) := fun i j => v i * X i j
def mask [DecidableEq I] (S : Finset I) (X : I → J → ℝ) :=
  fun i j => if i ∈ S then X i j else 0

theorem mul_sq_sum (c : ℝ) (x : J → ℝ) :
    sq (fun j => c * x j) = c^2 * sq x := by simp only [sq,mul_pow,mul_sum]

theorem error_expand (X Y : I → J → ℝ) :
    errSq X Y = frobSq X + frobSq Y - 2 * dotF X Y := by
  simp only [errSq,distSq,sq,frobSq,dotF,mul_sum,← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Squared relative error at most 1/2 gives a positive cosine with square at least 1/2. -/
theorem cosine_bound (X Y : I → J → ℝ) (hy : 0 < frobSq Y)
    (he : 2 * errSq X Y ≤ frobSq Y) :
    0 < dotF X Y ∧ frobSq X * frobSq Y ≤ 2 * dotF X Y ^ 2 := by
  have hx : 0 ≤ frobSq X := sum_nonneg fun _ _ => sq_nonneg _
  have h : 2 * frobSq X + frobSq Y ≤ 4 * dotF X Y := by
    linarith [error_expand X Y]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  constructor
  · linarith
  · nlinarith [_root_.sq_nonneg (2 * frobSq X - frobSq Y)]

variable [DecidableEq I]

theorem mask_sq (u : I → J → ℝ) (hu : ∀ i, sq (u i) = 1) (S : Finset I) :
    frobSq (mask S u) = (S.card : ℝ) := by
  have he (i : I) : sq (mask S u i) = if i ∈ S then 1 else 0 := by
    by_cases h : i ∈ S
    · simp only [sq,mask,h,ite_true]; exact hu i
    · simp [sq,mask,h]
  simp [frobSq,he]

theorem truncate_error (u : I → J → ℝ) (hu : ∀ i, sq (u i) = 1) (S : Finset I)
    (q : I → ℝ) (hq : ∀ i, 0 < q i) :
    errSq (scale (Real.sqrt ∘ q) (mask S u)) (scale (Real.sqrt ∘ q) u) =
      ∑ i ∈ Sᶜ, q i := by
  have he (i : I) (hi : i ∉ S) :
      distSq (scale (Real.sqrt ∘ q) (mask S u) i) (scale (Real.sqrt ∘ q) u i) = q i := by
    simp only [distSq,scale,mask,hi,ite_false, mul_zero,zero_sub]
    change sq (fun j => -(Real.sqrt (q i) * u i j)) = _
    simp_rw [← neg_mul]
    rw [mul_sq_sum,neg_sq,Real.sq_sqrt (hq i).le,hu,mul_one]
  unfold errSq
  rw [← sum_add_sum_compl S]
  have zer : ∀ i ∈ S,
      distSq (scale (Real.sqrt ∘ q) (mask S u) i) (scale (Real.sqrt ∘ q) u i) = 0 :=
    fun i hi => by simp [distSq,sq,scale,mask,hi]
  rw [sum_eq_zero zer,zero_add]
  exact sum_congr rfl fun i hi => he i (mem_compl.mp hi)

/-- Rowwise filtering and inverse amplitude scaling is one diagonal local map. -/
theorem rescale_good (u X : I → J → ℝ) (S : Finset I)
    (q : I → ℝ) (hq : ∀ i, 0 < q i)
    (good : ∀ i ∈ S, 2 * distSq (X i) (scale (Real.sqrt ∘ q) u i) ≤ q i) :
    ∃ v : I → ℝ, 2 * errSq (scale v X) (mask S u) ≤ (S.card : ℝ) := by
  let v i := if i ∈ S then (Real.sqrt (q i))⁻¹ else 0
  refine ⟨v,?_⟩
  unfold errSq
  have count : (S.card : ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by simp
  rw [mul_sum,count]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hs : 0 < Real.sqrt (q i) := Real.sqrt_pos.mpr (hq i)
    have e : distSq (scale v X i) (mask S u i) =
        (Real.sqrt (q i))⁻¹ ^ 2 * distSq (X i) (scale (Real.sqrt ∘ q) u i) := by
      unfold distSq
      rw [← mul_sq_sum]
      congr 1
      funext j
      simp only [scale,mask,v,hi,ite_true,Function.comp_apply]
      field_simp
    rw [e, inv_pow, Real.sq_sqrt (hq i).le, mul_left_comm, inv_mul_le_iff₀ (hq i),mul_one]
    exact good i hi
  · simp [distSq,sq,scale,v,hi,mask]

/-- The total probability of words violating the row error budget is
at most twice the squared approximation error. -/
theorem good_mass (q e : I → ℝ) (he : ∀ i, 0 ≤ e i)
    (unit : ∑ i, q i = 1) (T : Finset I) (tail : (∑ i ∈ Tᶜ, q i) ≤ 1/4)
    (err : ∑ i, e i ≤ 1/8) :
    1 ≤ 2 * ∑ i ∈ T.filter (fun i => 2 * e i ≤ q i), q i := by
  let ok := fun i => 2 * e i ≤ q i
  have bad : ∑ i ∈ T.filter (fun i => ¬ok i), q i ≤ 2 * ∑ i, e i := by
    rw [mul_sum]
    exact (sum_le_sum (fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by linarith [he i])
  have tot := sum_filter_add_sum_filter_not T ok q
  rw [← sum_add_sum_compl T] at unit
  change 1 ≤ 2 * ∑ i ∈ T.filter ok, q i
  linarith

end PLDR.Coding
