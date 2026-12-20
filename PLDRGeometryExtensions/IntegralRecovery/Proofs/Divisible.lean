module
public import Proofs.Energy

/-! Minors, divisibility and grid error. The matrix argument follows the
two-error estimate of OpenAI, Arithmetic tensor geometry, Theorem 2.1. -/
@[expose] public section
noncomputable section
namespace PLGADistortion
open Matrix Finset Module
variable {I J : Type} [Fintype I] [Fintype J]

def castZ (M : Matrix I J ℤ) := M.map (Int.castRingHom ℝ)

lemma choose_rows (M : Matrix I J ℝ) :
    ∃ e : Fin M.rank ↪ I, LinearIndependent ℝ (M.row ∘ e) := by
  classical
  obtain ⟨K,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ M.row
  let _ := Fintype.ofInjective a ha
  have hc : Fintype.card K = M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank,hs,M.finrank_span_range_row]
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin M.rank) = Fintype.card K by simp [hc])
  exact ⟨⟨a ∘ e,ha.comp e.injective⟩,hi.comp e e.injective⟩

lemma full_minor (M : Matrix I I ℝ) :
    ∃ r c : Fin M.rank ↪ I, (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r,hr⟩ := choose_rows M
  let D := M.submatrix r id
  have hd : D.rank = M.rank := by
    have he : LinearIndependent ℝ D.row := hr
    rw [he.rank_matrix,Fintype.card_fin]
  have ht := choose_rows Dᵀ
  rw [rank_transpose,hd] at ht
  obtain ⟨c,hc⟩ := ht
  refine ⟨r,c,?_⟩
  have hl : LinearIndependent ℝ (M.submatrix r c)ᵀ.row := hc
  have hu := (Matrix.linearIndependent_row_iff_isUnit.mp hl)
  simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero

lemma subset_mass (M : Matrix I I ℝ) (r c : J ↪ I) :
    mass (M.submatrix r c) ≤ mass M := by
  unfold mass
  refine le_trans (sum_le_sum (s := univ) (g := fun j => ∑ i, (M i (c j))^2) ?_) ?_
  · intro j _
    simp only [submatrix_apply]
    rw [← sum_map (f := fun i => M i (c j) ^ 2) _ r]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  · rw [← sum_map (f := fun j => ∑ i, M i j ^ 2) _ c]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma determinant_dvd [DecidableEq I] (Z H : Matrix I I ℤ) (w : ℤ)
    (r : ℕ) (hr : (castZ Z).rank ≤ r) :
    w^(Fintype.card I-r) ∣ (Z + w • H).det := by
  classical
  change _ ∣ (Matrix.detRowAlternating (n := I) (R := ℤ)) (Z.row + (w • H).row)
  rw [AlternatingMap.map_add_univ]
  apply Finset.dvd_sum
  intro s _
  let D := Matrix.of (s.piecewise Z.row H.row)
  let v (i : I) := if i ∈ s then 1 else w
  have e : Matrix.of (s.piecewise Z.row (w • H).row) =
      Matrix.of fun i j => v i * D i j := by
    ext i j
    have hh : (w • H).row i j = w * H.row i j := rfl
    by_cases hi : i ∈ s
    · simp [Finset.piecewise,D,v,hi]
    · simpa only [of_apply,Finset.piecewise,D,v,ite_eq_right hi] using hh
  change _ ∣ (Matrix.of (s.piecewise Z.row (w • H).row)).det
  rw [e, det_mul_column]
  by_cases hD : D.det = 0
  · simp [hD]
  have hreal : (castZ D).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix D).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hD
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hreal
  have hli' : LinearIndependent ℝ ((castZ Z).submatrix (Subtype.val : s → I) id).row := by
    have he : ((castZ Z).submatrix (Subtype.val : s → I) id).row =
        (castZ D).row ∘ (Subtype.val : s → I) := by
      ext i j
      simp [castZ,D,Finset.piecewise,i.property]
    rw [he]
    exact hli.comp _ Subtype.val_injective
  have hs := (Matrix.rank_submatrix_le (castZ Z) (Subtype.val : s → I) id).trans hr
  rw [hli'.rank_matrix, Fintype.card_coe] at hs
  apply dvd_mul_of_dvd_left
  have hp : ∏ i, v i = w ^ (Fintype.card I-s.card) := by
    rw [← prod_mul_prod_compl s]
    have h1 : ∏ i ∈ s, v i = 1 := prod_eq_one fun i hi => by simp [v,hi]
    have h2 : ∏ i ∈ sᶜ, v i = ∏ _i ∈ sᶜ, w :=
      prod_congr rfl fun i hi => by simp [v,mem_compl.mp hi]
    rw [h1,h2,prod_const,card_compl,one_mul]
  rw [hp]
  exact pow_dvd_pow _ (Nat.sub_le_sub_left hs _)

end PLGADistortion
