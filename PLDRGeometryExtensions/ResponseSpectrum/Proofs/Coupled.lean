module
public import Proofs.Selection

@[expose] public section
/- A single strict sum bound controls all deletion counts.
Sort weights and energies separately. No strict ordering of ties is needed. -/
noncomputable section
namespace PLGASelection
open Matrix Finset
variable {I O P : Type} [Fintype I] [Fintype O] [Fintype P] [DecidableEq I]

/-- Sort the indices, keeping every tied value with its multiplicity. -/
def ascending {α : Type} [Fintype α] (f : α → ℝ) : Fin (Fintype.card α) ≃ α :=
  let e := (Fintype.equivFin α).symm
  (Tuple.sort (f ∘ e)).trans e

def descending {α : Type} [Fintype α] (f : α → ℝ) := ascending (fun i => -f i)

/-- Decreasing eigenvalues of the full input Gram, indexed from zero. -/
def pooled (J : P → Matrix O I ℝ) (k : ℕ) : ℝ :=
  if h : k < Fintype.card I then
    eigen (full J) (descending (eigen (full J)) ⟨k,h⟩)
  else 0

def energy (J : P → Matrix O I ℝ) (v : I → ℝ) (i : Fin (Fintype.card P)) : ℝ :=
  actionSq (J (ascending (fun p => actionSq (J p) v) i)) v

/-- Use only for positive ranks at most min(n,pb) with positive r-th eigenvalue. -/
def cost (J : P → Matrix O I ℝ) (v : I → ℝ) (τ : ℝ) (b r : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin (Fintype.card P) => i.val*b < r),
    τ^2 * energy J v i / pooled J (r-1-i.val*b)

lemma ascending_mono {α : Type} [Fintype α] (f : α → ℝ) : Monotone (f ∘ ascending f) :=
  Tuple.monotone_sort (f ∘ (Fintype.equivFin α).symm)

lemma descending_anti {α : Type} [Fintype α] (f : α → ℝ) : Antitone (f ∘ descending f) :=
  fun _ _ h => neg_le_neg_iff.mp (ascending_mono (fun i => -f i) h)

lemma prefix_card {α : Type} [Fintype α] (e : Fin (Fintype.card α) ≃ α)
    (s : Finset α) (k : ℕ) (hs : ∀ i ∈ s, (e.symm i).val < k) : s.card ≤ k := by
  rw [← card_range k]
  exact card_le_card_of_injOn (fun i => (e.symm i).val)
    (fun i hi => mem_range.mpr (hs i hi))
    (fun _ _ _ _ hij => e.symm.injective (Fin.ext hij))

lemma above_pooled (J : P → Matrix O I ℝ) (k : ℕ) (hk : k < Fintype.card I) :
    above (full J) (pooled J k) ≤ k := by
  apply prefix_card (descending (eigen (full J)))
  intro i hi
  have lt := (mem_filter.mp hi).2
  rw [pooled, dite_eq_left hk] at lt
  by_contra! h
  have hu := descending_anti (eigen (full J))
    (show (⟨k,hk⟩ : Fin _) ≤ (descending (eigen (full J))).symm i from h)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hu
  exact lt.not_ge hu

lemma pooled_anti (J : P → Matrix O I ℝ) {j k : ℕ} (h : j ≤ k) (hk : k < Fintype.card I) :
    pooled J k ≤ pooled J j := by
  rw [pooled, dite_eq_left hk, pooled, dite_eq_left (h.trans_lt hk)]
  exact descending_anti (eigen (full J)) (show (⟨j,_⟩ : Fin _) ≤ ⟨k,_⟩ from h)

omit [DecidableEq I] in
lemma rearrange (J : P → Matrix O I ℝ) (v : I → ℝ) (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w (descending w i) * energy J v i ≤ actionSq (stack J w) v := by
  let g := fun p => actionSq (J p) v
  let σ := (descending w).trans (ascending g).symm
  rw [stack_sq J w hw, ← Equiv.sum_comp (descending w) (fun p => w p * actionSq (J p) v)]
  have h := ((descending_anti w).antivary (ascending_mono g)).sum_mul_le_sum_mul_comp_perm (σ:=σ)
  simpa only [g, σ, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, energy] using h

variable [DecidableEq P]

/-- On the common kernel of the discarded blocks the remaining weights are bounded by a. -/
lemma discard (J : P → Matrix O I ℝ) {b : ℕ} (hb : ∀ p, (J p).rank ≤ b)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (s : Finset P) {a t u : ℝ}
    (ha : 0 ≤ a) (hle : ∀ p ∉ s, w p ≤ a) (hut : a*u ≤ t) :
    above (stack J w) t ≤ s.card*b + above (full J) u := by
  refine le_trans (b:=(heavy J s).rank + above (full J) u) ?_
    (Nat.add_le_add_right (heavy_rank J hb s) _)
  apply comparison
  · intro x
    rw [heavy_sq]
    exact sum_nonneg fun _ _ => size_nn _
  intro x hx he
  rw [heavy_sq] at hx
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => show 0 ≤ actionSq (J i) x from size_nn _)).mp hx
  rw [stack_sq J w hw]
  calc
    _ ≤ a * actionSq (full J) x := by
      rw [full_sq,mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · rw [hz i hi,mul_zero,mul_zero]
      · exact mul_le_mul_of_nonneg_right (hle i hi) (size_nn _)
    _ ≤ a * (u * sizeSq x) := mul_le_mul_of_nonneg_left he ha
    _ ≤ t * sizeSq x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hut (size_nn _)

lemma ordered_cut (J : P → Matrix O I ℝ) {b : ℕ} (hb : ∀ p, (J p).rank ≤ b)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {r : ℕ} {t : ℝ} (h : r ≤ above (stack J w) t)
    (i : Fin (Fintype.card P)) (hi : i.val*b < r) :
    t < w (descending w i) * pooled J (r-1-i.val*b) := by
  let e := descending w
  let s := univ.filter fun p => (e.symm p).val < i.val
  have hs : s.card ≤ i.val := prefix_card e s _ fun p hp => (mem_filter.mp hp).2
  have hw' (p) (hp : p ∉ s) : w p ≤ w (e i) := by
    have hi' : i ≤ e.symm p := le_of_not_gt fun h' => hp (mem_filter.mpr ⟨mem_univ _,h'⟩)
    simpa only [Function.comp_apply, e, Equiv.apply_symm_apply] using descending_anti w hi'
  have hn : r ≤ Fintype.card I := h.trans (card_le_univ _)
  by_contra! hn'
  have hu := h.trans (discard J hb w hw s (hw _) hw' hn')
  have hc := hu.trans (Nat.add_le_add (Nat.mul_le_mul_right b hs)
    (above_pooled J (r-1-i.val*b) (by omega)))
  omega

lemma top_bound (A : Matrix O I ℝ) (i : I) : eigen A i ≤ topSq A :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

omit [DecidableEq P] in
lemma cost_mono (J : P → Matrix O I ℝ) (v : I → ℝ) (τ : ℝ) (b : ℕ) {r s : ℕ}
    (hrs : r ≤ s) (hn : s ≤ Fintype.card I) (hp : 0 < pooled J (s-1)) :
    cost J v τ b r ≤ cost J v τ b s := by
  by_cases hs : s = 0
  · rw [show r = s by omega]
  have pos (k) (hk : k ≤ s-1) : 0 < pooled J k :=
    hp.trans_le (pooled_anti J hk (by omega))
  unfold cost
  refine le_trans (sum_le_sum (g:=fun i : Fin (Fintype.card P) =>
      τ^2 * energy J v i / pooled J (s-1-i.val*b)) ?_) ?_
  · intro i _
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (size_nn _))
      (pos _ (Nat.sub_le _ _)) (pooled_anti J (by omega) (by omega))
  · apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).trans_le hrs⟩
    · intro i _ _
      exact div_nonneg (mul_nonneg (sq_nonneg _) (size_nn _)) (pos _ (Nat.sub_le _ _)).le

/-- A necessary strict inequality for every nonnegative whole-call weighting. -/
theorem coupled (J : P → Matrix O I ℝ) (v : I → ℝ) (hv : sizeSq v = 1)
    {τ : ℝ} (ht : 0 < τ) {b : ℕ} (_hb : 0 < b) (hrank : ∀ p, (J p).rank ≤ b)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {r : ℕ} (hr : 0 < r)
    (h : r ≤ numerical (stack J w) τ) :
    r ≤ min (Fintype.card I) (Fintype.card P * b) ∧
    0 < pooled J (r-1) ∧ cost J v τ b r < 1 := by
  let A := stack J w
  let ρ := topSq A
  have hn : r ≤ Fintype.card I := h.trans (card_le_univ _)
  have hρ : 0 < ρ := by
    obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_le h)
    exact lt_of_lt_of_le ((mul_nonneg (sq_nonneg _) (top_nonneg A)).trans_lt
      (mem_filter.mp hi).2) (top_bound A i)
  have ht' : 0 < τ^2 * ρ := by positivity
  have hp : r ≤ Fintype.card P * b := by
    have hu := h.trans (discard J hrank w hw univ (a:=0) (u:=topSq (full J))
      le_rfl (by simp) (by rw [zero_mul]; exact ht'.le))
    have hz : above (full J) (topSq (full J)) = 0 := by
      simp [above, fun i => not_lt.mpr (top_bound (full J) i)]
    simpa [hz] using hu
  let W := fun i => w (descending w i)
  let L := fun i : Fin (Fintype.card P) => pooled J (r-1-i.val*b)
  let s := univ.filter (fun i : Fin (Fintype.card P) => i.val*b < r)
  have cut (i) (hi : i ∈ s) : τ^2 * ρ < W i * L i :=
    ordered_cut J hrank w hw h i (mem_filter.mp hi).2
  have pos (i) (hi : i ∈ s) := pos_of_mul_pos_right (ht'.trans (cut i hi)) (hw _)
  have hp0 : 0 < Fintype.card P := Nat.pos_of_mul_pos_right (hr.trans_le hp)
  let j : Fin (Fintype.card P) := ⟨0,hp0⟩
  refine ⟨le_min hn hp, ?_, ?_⟩
  · simpa [L,j] using pos j (by simp [s,j,hr])
  let g := energy J v
  have ng (i) : 0 ≤ g i := size_nn _
  have total : ∑ i ∈ s, W i * g i ≤ ρ := by
    have hu := upper A v
    rw [hv,mul_one] at hu
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => mul_nonneg (hw _) (ng i))).trans ((rearrange J v w hw).trans hu)
  by_cases he : ∃ i ∈ s, 0 < g i
  · apply (mul_lt_mul_iff_left₀ hρ).mp
    rw [one_mul, cost, sum_mul]
    refine lt_of_lt_of_le (sum_lt_sum ?_ ?_) total
    · intro i hi
      rw [div_mul_eq_mul_div, div_le_iff₀ (pos i hi)]
      change τ^2 * g i * ρ ≤ W i * g i * L i
      rw [mul_right_comm, mul_right_comm (W i)]
      exact mul_le_mul_of_nonneg_right (cut i hi).le (ng i)
    · obtain ⟨i,hi,hg⟩ := he
      refine ⟨i,hi,?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (pos i hi)]
      change τ^2 * g i * ρ < W i * g i * L i
      rw [mul_right_comm, mul_right_comm (W i)]
      exact mul_lt_mul_of_pos_right (cut i hi) hg
  · push Not at he
    unfold cost
    rw [sum_eq_zero]
    · exact zero_lt_one
    intro i hi
    have hz : energy J v i = 0 := le_antisymm (he i hi) (ng i)
    rw [hz,mul_zero,zero_div]

omit [DecidableEq P] in
/-- Each earlier test follows from the coupled test, even with repeated eigenvalues. -/
lemma cost_implies_weighted (J : P → Matrix O I ℝ) (v : I → ℝ) (τ : ℝ) {b r : ℕ}
    (hn : r ≤ Fintype.card I) (hp : 0 < pooled J (r-1)) (hc : cost J v τ b r < 1)
    (l : ℕ) (hl : l < Fintype.card P) :
    r ≤ l*b + above (full J) (τ^2 * G J v (l+1)) := by
  by_cases hr : r ≤ l*b
  · exact hr.trans (Nat.le_add_right _ _)
  let k := r-1-l*b
  have hkn : k < Fintype.card I := by unfold k; omega
  have pos (j) (hj : j ≤ r-1) : 0 < pooled J j :=
    hp.trans_le (pooled_anti J hj (by omega))
  have pk : 0 < pooled J k := pos _ (Nat.sub_le _ _)
  let t := Iic (⟨l,hl⟩ : Fin (Fintype.card P))
  let e := ascending (fun p => actionSq (J p) v)
  have hg : G J v (l+1) ≤ ∑ i ∈ t, energy J v i := by
    have hg' := G_le J v (t.map e.toEmbedding)
    rw [card_map, sum_map, show t.card = l+1 by simp [t]] at hg'
    exact hg'
  have ht : τ^2 * G J v (l+1) < pooled J k := by
    apply (div_lt_one pk).mp
    refine lt_of_le_of_lt ?_ hc
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (sq_nonneg _)) pk.le) ?_
    rw [mul_sum, sum_div, cost]
    refine le_trans (sum_le_sum (g:=fun i : Fin (Fintype.card P) =>
        τ^2 * energy J v i / pooled J (r-1-i.val*b)) ?_) ?_
    · intro i hi
      have hi' : i.val*b ≤ l*b := Nat.mul_le_mul_right b (Fin.le_def.mp (mem_Iic.mp hi))
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (size_nn _))
        (pos _ (Nat.sub_le _ _)) (pooled_anti J (by unfold k; omega) (by omega))
    · apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have hi' : i.val*b ≤ l*b := Nat.mul_le_mul_right b (Fin.le_def.mp (mem_Iic.mp hi))
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      · intro i _ _
        exact div_nonneg (mul_nonneg (sq_nonneg _) (size_nn _)) (pos _ (Nat.sub_le _ _)).le
  let u := Iic (⟨k,hkn⟩ : Fin (Fintype.card I))
  let d := descending (eigen (full J))
  have hm : u.map d.toEmbedding ⊆ univ.filter (fun i => τ^2 * G J v (l+1) < eigen (full J) i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    refine mem_filter.mpr ⟨mem_univ _,ht.trans_le ?_⟩
    rw [pooled,dite_eq_left hkn]
    exact descending_anti (eigen (full J)) (mem_Iic.mp hj)
  have hc' : k+1 ≤ above (full J) (τ^2 * G J v (l+1)) := by
    simpa only [above, card_map, show u.card = k+1 by simp [u]] using card_le_card hm
  unfold k at hc'
  omega

end PLGASelection
