module
public import Mathlib

@[expose] public section
noncomputable section
namespace PLGACompression
open Matrix Finset Filter Topology

variable {I : Type} [Fintype I]

/-- A list of the largest b weights, represented by their indices.
All indices are used if the budget exceeds the alphabet size. -/
def Leading (p : I → ℝ) (b : ℕ) (s : Finset I) : Prop :=
  s.card = min b (Fintype.card I) ∧ (∀ i ∈ s, ∀ j ∉ s, p j ≤ p i)

lemma leading_exists (p : I → ℝ) (b : ℕ) : ∃ s, Leading p b s := by
  classical
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset I)) (min_le_right b _)
  rw [card_univ] at ht
  let S := univ.filter fun s : Finset I => s.card = min b (Fintype.card I)
  obtain ⟨s,hs,h⟩ := exists_max_image S (fun s => ∑ i ∈ s, p i)
    ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  refine ⟨s,(mem_filter.mp hs).2,?_⟩
  intro i hi j hj
  have hn : j ∉ s.erase i := fun hh => hj (mem_of_mem_erase hh)
  have hc : (insert j (s.erase i)).card = s.card := by
    rw [card_insert_of_notMem hn,card_erase_add_one hi]
  have hx := h _ (mem_filter.mpr ⟨mem_univ _,hc.trans (mem_filter.mp hs).2⟩)
  rw [sum_insert hn,← add_sum_erase s p hi] at hx
  linarith

lemma Leading.bound {p : I → ℝ} {b : ℕ} {s : Finset I} (hs : Leading p b s)
    (hp : ∀ i, 0 ≤ p i) (w : I → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1)
    (hb : ∑ i, w i ≤ b) : ∑ i, p i * w i ≤ ∑ i ∈ s, p i := by
  classical
  by_cases ho : sᶜ.Nonempty
  · obtain ⟨j,hj,hm⟩ := exists_max_image sᶜ p ho
    have hc : (s.card:ℝ) = b := by
      have hlt : s.card < Fintype.card I :=
        card_lt_univ_of_notMem (mem_compl.mp hj)
      exact_mod_cast (show s.card = b by have := hs.1; omega)
    have hi (i : I) : (p i - p j)*w i ≤ if i ∈ s then p i - p j else 0 := by
      split
      · rename_i h
        exact mul_le_of_le_one_right (sub_nonneg.mpr (hs.2 _ h j (mem_compl.mp hj))) (hw i).2
      · rename_i h
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm i (mem_compl.mpr h))) (hw i).1
    have hh := sum_le_sum (s:=univ) fun i _ => hi i
    simp only [sub_mul,sum_sub_distrib,← mul_sum,← sum_filter,
      show univ.filter (fun i => i ∈ s) = s by ext; simp,sum_const,nsmul_eq_mul,hc] at hh
    nlinarith [mul_le_mul_of_nonneg_left hb (hp j)]
  · have he : s = univ := by simpa using Finset.not_nonempty_iff_eq_empty.mp ho
    rw [he]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hw i).2

lemma Leading.best {p : I → ℝ} {b : ℕ} {s : Finset I} (hs : Leading p b s)
    (hp : ∀ i, 0 ≤ p i) (t : Finset I) (ht : t.card ≤ b) :
    ∑ i ∈ t, p i ≤ ∑ i ∈ s, p i := by
  classical
  have h := hs.bound hp (fun i => if i ∈ t then 1 else 0)
    (fun i => by split <;> simp) (by simpa using (show (t.card:ℝ) ≤ b by exact_mod_cast ht))
  simpa [← sum_filter] using h

end PLGACompression
