module
public import Proofs.Coupled

/- Consequences of the weighted Gram estimates for fixed panels. -/
@[expose] public section
noncomputable section
namespace PLGASelection
open Matrix Finset
variable {I O P : Type} [Fintype I] [Fintype O] [Fintype P] [DecidableEq I] [DecidableEq P]

/-- Positive directional energies allow rescaling without changing the set of stacks. -/
theorem normalized_cut (J : P → Matrix O I ℝ) (v : I → ℝ) (hv : sizeSq v = 1)
    (hg : ∀ p, 0 < actionSq (J p) v) {τ : ℝ} (ht : 0 < τ)
    {b : ℕ} (hb : 0 < b) (ho : Fintype.card O ≤ b)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {r : ℕ} (hr : 0 < r)
    (h : r ≤ numerical (stack J w) τ) :
    let K := fun p => (Real.sqrt (actionSq (J p) v))⁻¹ • J p
    r ≤ min (Fintype.card I) (Fintype.card P * b) ∧
    0 < pooled K (r-1) ∧
      (∑ i ∈ univ.filter (fun i : Fin (Fintype.card P) => i.val*b < r),
        τ^2 / pooled K (r-1-i.val*b)) < 1 := by
  intro K
  let u := fun p => w p * actionSq (J p) v
  have hu (p) : 0 ≤ u p := mul_nonneg (hw p) (hg p).le
  have eq : stack K u = stack J w := by
    ext ⟨p,o⟩ i
    change Real.sqrt (w p * actionSq (J p) v) *
      ((Real.sqrt (actionSq (J p) v))⁻¹ * J p o i) = Real.sqrt (w p) * J p o i
    rw [Real.sqrt_mul (hw p), mul_assoc, ← mul_assoc (Real.sqrt (actionSq (J p) v)),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hg p)).ne', one_mul]
  have en (p) : actionSq (K p) v = 1 := by
    have he := Real.sq_sqrt (hg p).le
    have hp := (hg p).ne'
    simp only [K, actionSq, sizeSq, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    change (Real.sqrt (actionSq (J p) v))⁻¹ * ((Real.sqrt (actionSq (J p) v))⁻¹ * actionSq (J p) v) = 1
    rw [← mul_assoc, ← sq, inv_pow, he, inv_mul_cancel₀ hp]
  have hK (p) : (K p).rank ≤ b := (Matrix.rank_le_card_height _).trans ho
  rw [← eq] at h
  obtain ⟨guard,hp,hs⟩ := coupled K v hv ht hb hK u hu hr h
  exact ⟨guard, hp, by simpa only [cost, energy, en, mul_one] using hs⟩

omit [DecidableEq P] in
/-- A pair of common unit directions bounds every nonnegative whole-call weighting. -/
theorem two_directions (J : P → Matrix O I ℝ) (x y : I → ℝ)
    (hx : sizeSq x = 1) (hy : sizeSq y = 1) (τ : ℝ)
    (hc : ∀ i, actionSq (J i) y ≤ τ^2 * actionSq (J i) x)
    (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) :
    numerical (stack J w) τ < Fintype.card I := by
  let A := stack J w
  let t := τ^2 * topSq A
  have hA : actionSq A y ≤ τ^2 * actionSq A x := by
    rw [stack_sq J w hw y, stack_sq J w hw x, mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm (τ^2)]
    exact mul_le_mul_of_nonneg_left (hc i) (hw i)
  have htop := upper A x
  rw [hx, mul_one] at htop
  have hb : actionSq A y ≤ t := hA.trans (mul_le_mul_of_nonneg_left htop (sq_nonneg τ))
  have hn : y ≠ 0 := by
    intro h
    simp [h, sizeSq] at hy
  change (high A t).card < Fintype.card I
  by_contra! hf
  have hall : high A t = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using hf)
  have hz : mask A (high A t)ᶜ *ᵥ y = 0 := by
    simp [hall, mask]
  have h := high_rayleigh A t y hz hn
  rw [hy, mul_one] at h
  exact (not_lt_of_ge hb) h

section Families
variable {D E : Type} [Fintype D] [Fintype E]

omit [DecidableEq I] [DecidableEq P] in
private lemma stack_family (J : P → Matrix O I ℝ) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (v : D → I → ℝ) :
    ∑ j, actionSq (stack J w) (v j) = ∑ p, w p * ∑ j, actionSq (J p) (v j) := by
  simp only [stack_sq J w hw, mul_sum]
  exact sum_comm

omit [DecidableEq P] in
/-- Finite factorizations of two positive trace-one forms suffice. Individual
    factors may vanish. The cutoff is strict, so equality also excludes full rank. -/
theorem mixed_exclusion (J : P → Matrix O I ℝ) (x : D → I → ℝ) (y : E → I → ℝ)
    (τ : ℝ) (hx : ∑ i, sizeSq (x i) = 1) (hy : ∑ j, sizeSq (y j) = 1)
    (hc : ∀ p, (∑ j, actionSq (J p) (y j)) ≤ τ^2 * ∑ i, actionSq (J p) (x i))
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    numerical (stack J w) τ < Fintype.card I := by
  let A := stack J w
  let t := τ^2 * topSq A
  have cap : ∑ i, actionSq A (x i) ≤ topSq A := by
    apply (sum_le_sum fun i _ => upper A (x i)).trans_eq
    rw [← mul_sum, hx, mul_one]
  have lim : ∑ j, actionSq A (y j) ≤ t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (sq_nonneg τ))
    unfold A
    rw [stack_family J w hw, stack_family J w hw, mul_sum]
    exact sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left (hc p) (hw p)).trans_eq
      (mul_left_comm _ _ _)
  change (high A t).card < Fintype.card I
  by_contra! h
  have full : high A t = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
  have ray (j) (hj : y j ≠ 0) : t * sizeSq (y j) < actionSq A (y j) :=
    high_rayleigh A t _ (by simp [full, mask]) hj
  have attained : ∃ j, y j ≠ 0 := by
    by_contra! he
    simp [he, sizeSq] at hy
  obtain ⟨j,hj⟩ := attained
  apply lim.not_gt
  calc
    t = ∑ k, t * sizeSq (y k) := by rw [← mul_sum, hy, mul_one]
    _ < _ := by
      refine sum_lt_sum ?_ ⟨j, mem_univ _, ray j hj⟩
      intro k _
      by_cases hk : y k = 0
      · simp [hk, actionSq, sizeSq]
      · exact (ray k hk).le

variable [DecidableEq D]

omit [DecidableEq I] [Fintype D] in
private lemma column_unit (Q : Matrix I D ℝ) (hq : Qᵀ * Q = 1) (j : D) :
    sizeSq (fun i => Q i j) = 1 := by
  simpa [sizeSq, dotProduct, Matrix.mul_apply] using congrArg (fun M => M j j) hq

omit [DecidableEq I] in
private lemma projection_le (Q : Matrix I D ℝ) (hq : Qᵀ * Q = 1) (z : I → ℝ) :
    sizeSq (Qᵀ *ᵥ z) ≤ sizeSq z := by
  let a := Qᵀ *ᵥ z
  have h : sizeSq (Q *ᵥ a) = sizeSq a := by
    change actionSq Q a = _
    rw [← act, hq, one_mulVec]
    rfl
  have e : z ⬝ᵥ (Q *ᵥ a) = sizeSq a := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    rfl
  have rem := size_nn (z - Q *ᵥ a)
  change sizeSq a ≤ _
  unfold sizeSq at *
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (Q *ᵥ a) z] at rem
  linarith only [rem,h,e]

/-- Bound the dimension lost by charging the projection mass above the cutoff
    to the energy budget. Below it, each eigenvector contributes at most one. -/
private lemma count_mass (A : Matrix O I ℝ) (d : I → ℝ) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    {τ T : ℝ} (ht : 0 < τ) (hT : 0 ≤ T)
    (cost : ∑ i, eigen A i * d i ≤ T * (τ^2 * topSq A)) :
    (numerical A τ : ℝ) + ∑ i, d i ≤ (Fintype.card I : ℝ) + T := by
  let t := τ^2 * topSq A
  let s := high A t
  have spent : ∑ i ∈ s, d i ≤ T := by
    rcases (top_nonneg A).eq_or_lt with z | pos
    · have empty : s = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have lt : t < eigen A i := (mem_filter.mp hi).2
        have et : t = 0 := by simp [t, ← z]
        exact lt.not_ge ((top_bound A i).trans_eq (z.symm.trans et.symm))
      simpa [empty]
    have tp : 0 < t := mul_pos (sq_pos_of_pos ht) pos
    apply le_of_mul_le_mul_right _ tp
    rw [sum_mul]
    refine le_trans ?_ cost
    refine le_trans (b := ∑ i ∈ s, eigen A i * d i) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    · intro i hi
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt (mem_filter.mp hi).2) (hd i).1
    · intro i _ _
      obtain ⟨v,_,hv⟩ := eigen_unit A i
      rw [← hv]
      exact mul_nonneg (size_nn _) (hd i).1
  have rest : ∑ i ∈ sᶜ, d i ≤ ∑ _i ∈ sᶜ, (1:ℝ) :=
    sum_le_sum fun i _ => (hd i).2
  have total := sum_add_sum_compl s (fun _ => (1:ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at rest total
  change (s.card : ℝ) + ∑ i, d i ≤ _
  rw [← sum_add_sum_compl s d]
  linarith only [total, spent, rest]

omit [DecidableEq P] in
/-- An orthonormal common subspace gives a simultaneous rank cap for every
    nonnegative call weighting. The budget T is real and need not be integral. -/
theorem trace_bound (J : P → Matrix O I ℝ) (Q : Matrix I D ℝ)
    (hq : Qᵀ * Q = 1) (x : I → ℝ) (hx : sizeSq x = 1)
    {τ T : ℝ} (ht : 0 < τ) (hT : 0 ≤ T)
    (hc : ∀ p, (∑ j, actionSq (J p) (fun i => Q i j)) ≤ T * τ^2 * actionSq (J p) x)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (numerical (stack J w) τ : ℝ) + Fintype.card D ≤ (Fintype.card I : ℝ) + T := by
  let A := stack J w
  let v := fun j i => Q i j
  let z := fun j => (basis A)ᵀ *ᵥ v j
  let d := fun i => ∑ j, (z j i)^2
  have norm (j) : ∑ i, (z j i)^2 = 1 := by
    have unit := isom A ((basis A)ᵀ *ᵥ v j)
    rw [coords, show sizeSq (v j) = 1 from column_unit Q hq j] at unit
    simpa only [z, pow_two, sizeSq, dotProduct] using unit.symm
  have mass : ∑ i, d i = (Fintype.card D : ℝ) := by
    unfold d
    rw [sum_comm]
    simp [norm]
  rw [← mass]
  apply count_mass A d _ ht hT
  · have bound := upper A x
    rw [hx, mul_one] at bound
    calc
      _ = ∑ j, actionSq A (v j) := by
        simp only [d, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        simpa only [z, coords] using (in_basis A ((basis A)ᵀ *ᵥ v j)).symm
      _ ≤ T * τ^2 * actionSq A x := by
        unfold A
        rw [stack_family J w hw, stack_sq J w hw, mul_sum]
        exact sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left (hc p) (hw p)).trans_eq
          (mul_left_comm _ _ _)
      _ ≤ T * τ^2 * topSq A := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := mul_assoc _ _ _
  · intro i
    refine ⟨sum_nonneg fun j _ => sq_nonneg _, ?_⟩
    let b := fun k => basis A k i
    have entry (j) : z j i = (Qᵀ *ᵥ b) j := dotProduct_comm b (v j)
    have h := (projection_le Q hq b).trans_eq (column_unit (basis A) (orth A).2 i)
    simpa only [d, entry, pow_two, sizeSq, dotProduct] using h

end Families

end PLGASelection
