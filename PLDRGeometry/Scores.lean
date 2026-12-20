module

public import PLDRGeometry.Rate
public import PLDRGeometry.Identities

@[expose] public section

/-! From a nonzero real score matrix to its positive singular-value support. -/
noncomputable section
open Finset Matrix Filter Topology PLDR.Wires
namespace PLDR.Coding

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D]
variable (G : Matrix E D ℝ)

abbrev Support := {i : D // 0 < sv G i}

omit [DecidableEq D] in
theorem frob_pos (hg : G ≠ 0) : 0 < frobSq G := by
  by_contra! h
  apply hg
  ext i j
  have hi : sq (G i) ≤ 0 :=
    (single_le_sum (f := fun a => sq (G a)) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  have hj := (single_le_sum (f := fun b => G i b ^ 2) (fun _ _ => _root_.sq_nonneg _)
    (mem_univ j)).trans hi
  exact sq_eq_zero_iff.mp (le_antisymm hj (_root_.sq_nonneg _))

theorem support_mass : ∑ i : Support G, (sv G i.val)^2 = frobSq G := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < sv G i) (fun i => sv G i ^ 2)
  have hz : (∑ i : {i : D // ¬ 0 < sv G i}, (sv G i.val)^2) = 0 := by
    apply sum_eq_zero; intro i _
    have he : sv G i.val = 0 := le_antisymm (not_lt.mp i.property) (Real.sqrt_nonneg _)
    rw [he]; norm_num
  rw [hz,add_zero] at h
  rw [sv_trace]
  exact h

def scoreSource (hg : G ≠ 0) : Source (Support G) where
  p i := sv G i.val ^ 2 / frobSq G
  pos i := div_pos (pow_pos i.property _) (frob_pos G hg)
  total := by rw [← sum_div,support_mass,div_self (frob_pos G hg).ne']

/-- Dense-score rate for any nonzero matrix. The tensor network is expressed
in singular coordinates on its support. The local cost and correlation rules
are supplied for each block length as described in Model.lean. -/
theorem score_rate (hg : G ≠ 0) (m n : ℕ) [NeZero m] [NeZero n]
    (lQO lKO lQK W : ℝ) (hl : 0 ≤ lQK) (hw : 0 ≤ W)
    (law : Laws (Support G) (Fin m × Fin n) (lQO * bits m + lKO * bits n) lQK W) :
    sInf (rates (scoreSource G hg) law) =
      lQO * bits m + lKO * bits n +
        lQK * ∑ i : Support G, (sv G i.val ^ 2 / frobSq G) *
          (-bits (sv G i.val ^ 2 / frobSq G)) :=
  dense_rate _ _ hl hw

/-- The sequence-wise lower limit for dense scores in Proposition A.5 on positive singular support.
The cost per copy may have infinite upper or lower limit. -/
theorem score_eventual_lower (hg : G ≠ 0) (m n : ℕ) [NeZero m] [NeZero n]
    (lQO lKO lQK W : ℝ) (hl : 0 ≤ lQK) (hw : 0 ≤ W)
    (law : Laws (Support G) (Fin m × Fin n) (lQO * bits m + lKO * bits n) lQK W)
    {c e : ℕ → ℝ} {M : ℕ → ℕ}
    (hrep : ∀ᶠ k in atTop, 0 < M k ∧ ∃ X, (law k).feasible X (c k) (M k) ∧
      errSq X (target (scoreSource G hg)
        (dense (Word (Support G) k) (Word (Fin m × Fin n) k))) = e k)
    (herr : Tendsto e atTop (𝓝 0))
    (hm : Tendsto (fun k => bits (M k) / k) atTop (𝓝 0))
    {q : ℝ} (hq : q < lQO * bits m + lKO * bits n +
      lQK * ∑ i : Support G, (sv G i.val ^ 2 / frobSq G) *
        (-bits (sv G i.val ^ 2 / frobSq G))) :
    ∀ᶠ k in atTop, q < c k / k :=
  eventual_lower (scoreSource G hg) law hl hw hrep herr hm hq

end PLDR.Coding
