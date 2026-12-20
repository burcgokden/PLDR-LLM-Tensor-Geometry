module
public import Proofs.Coupled

/- Average directional energies within each call using one common distribution.
The resulting energies satisfy the strict inequality in Proofs.Coupled. -/
@[expose] public section
noncomputable section
namespace PLGASelection
open Matrix Finset
variable {I O P D : Type} [Fintype I] [Fintype O] [Fintype P]
  [Fintype D] [DecidableEq I] [DecidableEq P]

/-- Mix energies before sorting. One distribution is used across all calls. -/
theorem coupled_mixture (J : P → Matrix O I ℝ)
    (v : D → I → ℝ) (hv : ∀ d, sizeSq (v d) = 1)
    (α : D → ℝ) (ha : ∀ d, 0 ≤ α d) (htot : ∑ d, α d = 1)
    {τ : ℝ} (ht : 0 < τ) {b : ℕ} (hb : 0 < b) (hrank : ∀ p, (J p).rank ≤ b)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {r : ℕ} (hr : 0 < r)
    (h : r ≤ numerical (stack J w) τ) :
    let g := fun p => ∑ d, α d * actionSq (J p) (v d)
    r ≤ min (Fintype.card I) (Fintype.card P * b) ∧
    0 < pooled J (r-1) ∧
    (∑ i ∈ univ.filter (fun i : Fin (Fintype.card P) => i.val*b < r),
      τ^2 * g (ascending g i) / pooled J (r-1-i.val*b)) < 1 := by
  intro g
  have hd : Nonempty D := by
    by_contra! hempty
    simp at htot
  obtain ⟨d⟩ := hd
  obtain ⟨cap, pos0, _⟩ := coupled J (v d) (hv d) ht hb hrank w hw hr h
  refine ⟨cap, pos0, ?_⟩
  let A := stack J w
  let ρ := topSq A
  have hρ : 0 < ρ := by
    obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_le h)
    exact ((mul_nonneg (sq_nonneg _) (top_nonneg A)).trans_lt
      (mem_filter.mp hi).2).trans_le (top_bound A i)
  have ng (p) : 0 ≤ g p := sum_nonneg fun j _ => mul_nonneg (ha j) (size_nn _)
  have avg : ∑ p, w p * g p ≤ ρ := by
    calc
      _ = ∑ j, α j * actionSq A (v j) := by
        simp only [g, A, stack_sq J w hw, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => mul_left_comm _ _ _
      _ ≤ ∑ j, α j * ρ := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ha j)
        simpa only [hv j, mul_one] using upper A (v j)
      _ = ρ := by rw [← sum_mul, htot, one_mul]
  let W := fun i => w (descending w i)
  let G := fun i => g (ascending g i)
  have sorted : ∑ i, W i * G i ≤ ρ := by
    let σ := (descending w).trans (ascending g).symm
    have hl := ((descending_anti w).antivary
      (ascending_mono g)).sum_mul_le_sum_mul_comp_perm (σ:=σ)
    rw [← Equiv.sum_comp (descending w) (fun p => w p * g p)] at avg
    refine le_trans ?_ avg
    simpa only [W, G, σ, Function.comp_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply] using hl
  let s := univ.filter (fun i : Fin (Fintype.card P) => i.val*b < r)
  let L := fun i : Fin (Fintype.card P) => pooled J (r-1-i.val*b)
  have total : ∑ i ∈ s, W i * G i ≤ ρ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => mul_nonneg (hw _) (ng _))).trans sorted
  have cut (i) (hi : i ∈ s) : τ^2 * ρ < W i * L i :=
    ordered_cut J hrank w hw h i (mem_filter.mp hi).2
  have pos (i) (hi : i ∈ s) : 0 < L i :=
    pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos ht) hρ).trans (cut i hi)) (hw _)
  change (∑ i ∈ s, τ^2 * G i / L i) < 1
  by_cases he : ∃ i ∈ s, 0 < G i
  · apply (mul_lt_mul_iff_left₀ hρ).mp
    rw [one_mul, sum_mul]
    refine lt_of_lt_of_le (sum_lt_sum ?_ ?_) total
    · intro i hi
      rw [div_mul_eq_mul_div, div_le_iff₀ (pos i hi), mul_right_comm, mul_right_comm (W i)]
      exact mul_le_mul_of_nonneg_right (cut i hi).le (ng _)
    · obtain ⟨i,hi,hg⟩ := he
      refine ⟨i,hi,?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (pos i hi), mul_right_comm, mul_right_comm (W i)]
      exact mul_lt_mul_of_pos_right (cut i hi) hg
  · push Not at he
    rw [sum_eq_zero]
    · exact zero_lt_one
    intro i hi
    have hz : G i = 0 := le_antisymm (he i hi) (ng _)
    rw [hz, mul_zero, zero_div]

end PLGASelection
