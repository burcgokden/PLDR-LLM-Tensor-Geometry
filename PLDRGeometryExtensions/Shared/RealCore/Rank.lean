module

public import RealCore.TokenWire

/-! The output cut in the original feature coordinates. -/
@[expose] public section
noncomputable section
namespace PLDR.Wires
open Matrix Finset Slices
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A symmetric array is determined by its unordered entries. When its
total is zero the diagonal entry at o can also be dropped. -/
theorem symmetric_bound (X : PairMatrix I) (o : I) (c : Bool)
    (hs : ∀ i j k, X (i,j) k = X (j,i) k)
    (hz : c = true → ∀ k, ∑ p, X p k = 0) :
    X.rank ≤ (Fintype.card I + 1).choose 2 - (if c then 1 else 0) := by
  classical
  let S := {p : Sym2 I // ¬(c = true ∧ p = s(o,o))}
  have card : Fintype.card S = (Fintype.card I + 1).choose 2 - (if c then 1 else 0) := by
    dsimp only [S]
    rw [Fintype.card_subtype_compl, Sym2.card]
    cases c <;> simp
  have rep : ∀ p : Sym2 I, ∃ q : I × I, s(q.1,q.2) = p := by
    intro p
    induction p using Sym2.inductionOn with
    | _ i j => exact ⟨(i,j),rfl⟩
  let r (p : S) := (rep p.val).choose
  let f : LinearMap.range X.mulVecLin →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v p => v.val (r p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices Function.Injective f by
    simpa only [Matrix.finrank_range_mulVecLin, Module.finrank_pi, card] using
      LinearMap.finrank_le_finrank_of_injective this
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  obtain ⟨u,hu⟩ := v.property
  have off (i j : I) (h : ¬(c = true ∧ s(i,j) = s(o,o))) : v.val (i,j) = 0 := by
    let p : S := ⟨s(i,j),h⟩
    have e : s((r p).1,(r p).2) = s(i,j) := (rep p.val).choose_spec
    have hh : v.val ((r p).1,(r p).2) = 0 := congrFun hv p
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩
    · rwa [a,b] at hh
    · rw [a,b, ← hu] at hh
      rw [← hu]
      simpa only [mulVecLin_apply, mulVec, dotProduct, hs j i] using hh
  apply Subtype.ext
  funext ⟨i,j⟩
  by_cases h : c = true ∧ s(i,j) = s(o,o)
  · have he : (i,j) = (o,o) := by simpa [Sym2.eq_iff] using h.2
    have total : ∑ p, v.val p = 0 := by
      rw [← hu, mulVecLin_apply]
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hz h.1, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (i,j)] at total
    · exact total
    · rintro ⟨a,b⟩ _ hne
      apply off
      intro e
      exact hne ((show (a,b) = (o,o) by simpa [Sym2.eq_iff] using e.2).trans he.symm)
    · simp
  · exact off i j h

theorem power_rank_le (X : PairMatrix I) (N : ℕ) :
    (power X N).rank ≤ X.rank ^ N := by
  classical
  let f := X.mulVecLin
  let e : LinearMap.range f ≃ₗ[ℝ] (Fin X.rank → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Matrix.finrank_range_mulVecLin, f])
  let A := LinearMap.toMatrix' ((LinearMap.range f).subtype.comp e.symm.toLinearMap)
  let B := LinearMap.toMatrix' (e.toLinearMap.comp f.rangeRestrict)
  have hf : A * B = X := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix']
    ext v
    simp [f]
  let M : Matrix ((Fin N → I) × (Fin N → I)) (Fin N → Fin X.rank) ℝ :=
    Matrix.of fun x z => ∏ i, A (x.1 i, x.2 i) (z i)
  let P : Matrix (Fin N → Fin X.rank) ((Fin N → I) × (Fin N → I)) ℝ :=
    Matrix.of fun z y => ∏ i, B (z i) (y.1 i, y.2 i)
  have hp : power X N = M * P := by
    ext x y
    change (∏ i, X (x.1 i, x.2 i) (y.1 i, y.2 i)) = _
    conv_lhs => rw [← hf]
    simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, M, P, of_apply]
  rw [hp]
  simpa using (Matrix.rank_mul_le_left M P).trans (Matrix.rank_le_card_width M)

theorem density_le {X R T : PairMatrix I} {B : Mat I} {p : ℝ}
    (h : SliceProjector X p B R T) :
    (Fintype.card I : ℝ)^2 * p ≤ X.rank := by
  have proj : LinearMap.IsProj (LinearMap.range T.mulVecLin) T.mulVecLin := by
    refine ⟨fun v => LinearMap.mem_range_self _ _, ?_⟩
    rintro _ ⟨v,rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h.idem]
  have ht := proj.trace
  rw [Matrix.finrank_range_mulVecLin] at ht
  rw [Matrix.trace_mulVecLin_eq] at ht
  have lower : T.rank ≤ X.rank := by
    conv_lhs => rw [h.factor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have eq : (Fintype.card I : ℝ)^2 * p = T.trace := by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Matrix.diag_apply, show ∀ j, (∑ i, T (i,j) (i,j)) = (Fintype.card I : ℝ) * p from
      fun j => by simpa using h.bal j j, sq, mul_assoc]
  rw [eq, ht]
  exact_mod_cast lower


variable {K : Type} [Fintype K] [DecidableEq K]

/-- Exact real output rank for ordinary and centered slices in every power. -/
theorem polar_rank (h3 : 3 ≤ Fintype.card (Option K)) (c : Bool) (N : ℕ) :
    let d := Fintype.card (Option K)
    let P : Mat (Option K) := if c then centering (Option K) else 1
    (power (blockSlices (polar P)) N).rank =
      ((d+1).choose 2 - (if c then 1 else 0)) ^ N := by
  intro d P
  let X := blockSlices (polar P)
  have hs (i j : Option K) (k : Option K × Option K) : X (i,j) k = X (j,i) k := by
    simp only [X, blockSlices, polar, mid, swapped, wire_apply, Matrix.of_apply]
    rw [add_comm]
  have hz (hc : c = true) (k : Option K × Option K) : ∑ p, X p k = 0 := by
    have hp (j : Option K) : ∑ i, P j i = 0 := by
      have h : (Fintype.card (Option K) : ℝ) ≠ 0 := by positivity
      simp only [P, hc, ite_true, centering, of_apply, sum_sub_distrib, sum_ite_eq,
        mem_univ, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    simp only [X, Fintype.sum_prod_type, blockSlices, polar, mid, swapped, wire_apply,
      Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib]
    simp [hp]
  apply le_antisymm ((power_rank_le X N).trans
    (Nat.pow_le_pow_left (symmetric_bound X none c hs hz) N))
  let r := (d+1).choose 2 - (if c then 1 else 0)
  have he : (r : ℝ) = d*((d:ℝ)+1)/2 - (if c then 1 else 0) := by
    have h : (if c then 1 else 0) ≤ (d+1).choose 2 := by
      have : 0 < (d+1).choose 2 := Nat.choose_pos (by dsimp [d]; omega)
      split <;> omega
    unfold r
    rw [Nat.cast_sub h, Nat.cast_choose_two]
    cases c <;> simp <;> ring
  have cert : ∃ B R T, SliceProjector X ((r:ℝ)/(d:ℝ)^2) B R T := by
    rw [he]
    cases c
    · simp only [Bool.false_eq_true, ite_false, sub_zero]
      exact ⟨_,_,_,polar_projector (I := Option K)⟩
    · exact ⟨_,_,_,centered_projector h3⟩
  obtain ⟨B,R,T,h⟩ := cert
  have lb := density_le (power_projector h N)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at lb
  have hd : (d : ℝ) ≠ 0 := by dsimp [d]; positivity
  have e : ((d : ℝ)^N)^2 * ((r:ℝ)/(d:ℝ)^2)^N = (r:ℝ)^N := by
    rw [pow_right_comm, ← mul_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hd)]
  rw [e] at lb
  exact_mod_cast lb


/-- Necessary number of labels, even for joint preprocessing of token
and feature indices. A nonempty token set is essential for the cut. -/
theorem sharp_cut {S J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype J] [DecidableEq J] (h3 : 3 ≤ Fintype.card (Option K)) (c : Bool) (N : ℕ) :
    let d := Fintype.card (Option K)
    let W := Fin N → Option K
    let P : Mat (Option K) := if c then centering (Option K) else 1
    let X := power (blockSlices (polar P)) N
    ∀ (F : Matrix ((S × W) × (S × W)) ((S × J × W) × (S × W)) ℝ)
      (L : Matrix (W × W) (J × (W × W)) ℝ),
      F * tokenBlocks (1 : Mat S) (attachWire J X) * Lᵀ =
        tokenBlocks (1 : Mat S) (blockSlices (full W)) →
      (d^N)^2 ≤ Fintype.card J * ((d+1).choose 2 - (if c then 1 else 0))^N := by
  intro d W P X F L h
  have e := raw_cut_with_tokens X F L h
  have hr : X.rank = ((d+1).choose 2 - (if c then 1 else 0)) ^ N := polar_rank h3 c N
  rw [hr] at e
  simpa only [W, Fintype.card_fun, Fintype.card_fin] using e

end PLDR.Wires
