module

public import PLDRGeometry.Rows

@[expose] public section

/-! Paired observations of two finite arrays. The outputs need not come
from a function of the recorded inputs. Distances are squared throughout. -/

noncomputable section
namespace PLDR
open Finset

variable {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K]
variable (U : I → J → ℝ) (A : I → K → ℝ)

/-- The square of the largest secant on distinct inputs. In ℝ, division
by zero gives zero, so equal inputs contribute only the default value.
The separate zero-distance condition in recorded_bound_iff is essential. -/
def secantSq : ℝ :=
  (univ : Finset (I × I)).sup' univ_nonempty fun p =>
    distSq (A p.1) (A p.2) / distSq (U p.1) (U p.2)

theorem secantSq_nonneg : 0 ≤ secantSq U A := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply le_trans _ (le_sup' (s := univ) _ (mem_univ (i, i)))
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The maximum controls every pair with a strictly positive denominator. -/
theorem distinct_pair_bound (i j : I) (h : 0 < distSq (U i) (U j)) :
    distSq (A i) (A j) ≤ secantSq U A * distSq (U i) (U j) := by
  apply (div_le_iff₀ h).mp
  rw [secantSq, le_sup'_iff]
  exact ⟨(i, j), mem_univ _, le_rfl⟩

/-- A nonnegative squared multiplier works exactly when it is large enough
on distinct pairs and there are no conflicting pairs at zero distance. -/
theorem recorded_bound_iff {b : ℝ} (hb : 0 ≤ b) :
    (∀ i j, distSq (A i) (A j) ≤ b * distSq (U i) (U j)) ↔
    secantSq U A ≤ b ∧ ∀ i j, distSq (U i) (U j) = 0 → distSq (A i) (A j) = 0 := by
  constructor
  · intro h
    constructor
    · apply sup'_le
      rintro ⟨i,j⟩ _
      have hu : 0 ≤ distSq (U i) (U j) := sq_nonneg _
      rcases hu.eq_or_lt with e | e
      · simpa only [← e, div_zero] using hb
      · exact (div_le_iff₀ e).mpr (h i j)
    · intro i j e
      exact le_antisymm (by simpa [e] using h i j) (sq_nonneg _)
  · rintro ⟨hb', same⟩ i j
    have hu : 0 ≤ distSq (U i) (U j) := sq_nonneg _
    rcases hu.eq_or_lt with e | e
    · rw [same i j e.symm, ← e, mul_zero]
    · exact (distinct_pair_bound U A i j e).trans (mul_le_mul_of_nonneg_right hb' hu)

/-- Energy on unordered pairs, retaining the output variation hidden by
coincident inputs. The correction is zero for consistent records. -/
theorem recorded_energy [LinearOrder I] :
    energy A ≤ secantSq U A * energy U +
      (∑ i, ∑ j ∈ univ.filter (i < ·),
        if distSq (U i) (U j) = 0 then distSq (A i) (A j) else 0) /
        (Fintype.card I : ℝ) := by
  rw [pair_energy A, pair_energy U, mul_div_assoc', ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with h
  · simp [h]
  · rw [add_zero]
    exact distinct_pair_bound U A i j (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h))

/-- If zero input distances always give zero output distances, the largest
squared secant controls all pairs, even if all inputs coincide. -/
theorem consistent_bound
    (same : ∀ i j, distSq (U i) (U j) = 0 → distSq (A i) (A j) = 0) :
    ∀ i j, distSq (A i) (A j) ≤ secantSq U A * distSq (U i) (U j) :=
  (recorded_bound_iff U A (secantSq_nonneg U A)).mpr ⟨le_rfl, same⟩

end PLDR
