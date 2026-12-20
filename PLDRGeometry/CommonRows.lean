module

public import PLDRGeometry.Rows

@[expose] public section

/-! A single pair of linear maps on the row index for all contexts.
The array indices are context, row and feature. No operation on the
row index is allowed to depend on the context or the feature. -/
noncomputable section
open Finset Matrix Filter Topology
namespace PLDR.CommonRows

variable {K I J : Type}

def average (I : Type) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun := mean
  map_add' := by intros; simp [mean, sum_add_distrib, add_div]
  map_smul' := by intros; simp [mean, ← mul_sum, mul_div_assoc]

def repeatRow (I : Type) : ℝ →ₗ[ℝ] (I → ℝ) where
  toFun := fun c _ => c
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Average only over rows. Context and feature indices pass through. -/
def compress [Fintype I] (A : K → I → J → ℝ) : Matrix K J ℝ :=
  Matrix.of fun k j => average I (fun i => A k i j)

def expand (I : Type) (B : Matrix K J ℝ) : K → I → J → ℝ :=
  fun k i j => repeatRow I (B k j) i

section Projection
variable [Fintype I] [Nonempty I]

theorem retract (B : Matrix K J ℝ) : compress (expand I B) = B := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  ext k j
  change mean (fun _ : I => B k j) = B k j
  simp [mean, hn, mul_comm]

/-- The same compression and expansion work simultaneously for all slices. -/
theorem fixed_iff (A : K → I → J → ℝ) :
    expand I (compress A) = A ↔ ∀ k i i', A k i = A k i' := by
  constructor
  · intro h
    rw [← h]
    exact fun _ _ _ => rfl
  · intro h
    obtain ⟨a⟩ := ‹Nonempty I›
    let B : Matrix K J ℝ := Matrix.of fun k => A k a
    have e : A = expand I B := by funext k i; exact h k i a
    rw [e, retract]

/-- Read a fixed row, using the same coordinate in every context. -/
def selectRow (a : I) (A : K → I → J → ℝ) : Matrix K J ℝ :=
  Matrix.of fun k => A k a

/-- The entries of this alternative row map are zero or one. -/
theorem select_iff (A : K → I → J → ℝ) (a : I) :
    expand I (selectRow a A) = A ↔ expand I (compress A) = A := by
  rw [fixed_iff]
  constructor
  · intro h k i i'
    exact (congrFun (congrFun h.symm k) i).trans (congrFun (congrFun h k) i')
  · intro h
    funext k i
    exact h k a i

/-- A sum of squares is zero precisely when every coordinate vanishes. -/
private theorem sq_zero {S : Type} [Fintype S] (x : S → ℝ) :
    sq x = 0 ↔ ∀ s, x s = 0 := by
  rw [sq, sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  simp

variable [Fintype J]

omit [Nonempty I] in
theorem energy_iff (A : K → I → J → ℝ) :
    (∀ k, energy (A k) = 0) ↔ expand I (compress A) = A := by
  simp only [energy, frobSq, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _),
    sq_zero, mem_univ, forall_const, centerRows, center, sub_eq_zero]
  constructor
  · intro h
    funext k i j
    exact (h k i j).symm
  · intro h k i j
    exact (congrFun (congrFun (congrFun h k) i) j).symm

private theorem scalar_loss (x : I → ℝ) (v : ℝ) :
    (∑ i, (x i - v)^2) = sq (center x) + Fintype.card I * (mean x - v)^2 := by
  have he (i) : (x i - v)^2 = (center x i)^2 +
      center x i * (2 * (mean x - v)) + (mean x - v)^2 := by
    unfold center
    ring
  simp only [he, sum_add_distrib, ← sum_mul, sum_center, zero_mul, add_zero,
    sum_const, card_univ, nsmul_eq_mul, sq]

private theorem slice_loss (X : I → J → ℝ) (v : J → ℝ) :
    (∑ i, distSq (X i) v) =
      energy X + Fintype.card I * distSq (fun j => mean (fun i => X i j)) v := by
  unfold distSq energy frobSq sq centerRows
  rw [sum_comm, sum_comm (s := (univ : Finset I)), mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => scalar_loss (fun i => X i j) (v j)

variable [Fintype K]

/-- One index is held fixed across all contexts before scoring the errors. -/
def selectedLoss (A : K → I → J → ℝ) (a : I) :=
  ∑ k, ∑ i, distSq (A k i) (selectRow a A k)

theorem sum_selected (A : K → I → J → ℝ) :
    (∑ a, selectedLoss A a) = Fintype.card I * (2 * ∑ k, energy (A k)) := by
  unfold selectedLoss
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  change (∑ i, ∑ a, distSq (A k i) (A k a)) = _
  rw [all_pairs]
  ring

theorem one_index (A : K → I → J → ℝ) :
    ∃ a, selectedLoss A a ≤ 2 * ∑ k, energy (A k) := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun a _ => h a)
  rw [sum_selected, sum_const, card_univ, nsmul_eq_mul] at hs
  exact lt_irrefl _ hs

/-- One index for the entire family, even when contexts have unequal weights.
The averaging argument is linear in the weights. Use nonnegative weights to
interpret the two sides as losses. -/
theorem weighted_one_index (A : K → I → J → ℝ) (w : K → ℝ) :
    ∃ a, (∑ k, w k * ∑ i, distSq (A k i) (A k a)) ≤
       2 * ∑ k, w k * energy (A k) := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun a _ => h a)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hs
  have he : (∑ k, ∑ a, w k * ∑ i, distSq (A k i) (A k a)) =
      (Fintype.card I : ℝ) * (2 * ∑ k, w k * energy (A k)) := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum, sum_comm, all_pairs]
    ring
  exact (ne_of_gt hs) he

/-- A single index controls total loss when a pointwise estimate bounds
each squared output error by a scaled squared generator error. In the
attention application, scale is the product of the two local factors. -/
theorem selected_head (A : K → I → J → ℝ) (w scale : K → ℝ) (loss : K → I → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (h : ∀ k a, loss k a ≤ (scale k)^2 * ∑ i, distSq (A k i) (A k a)) :
    ∃ a, (∑ k, w k * loss k a) ≤
      2 * ∑ k, w k * (scale k)^2 * energy (A k) := by
  obtain ⟨a, ha⟩ := weighted_one_index A (fun k => w k * (scale k)^2)
  refine ⟨a, le_trans ?_ ha⟩
  apply sum_le_sum
  intro k _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h k a) (hw k)

/-- Best repeated-row approximation, with an independent target row per context. -/
theorem projection_loss (A : K → I → J → ℝ) (V : Matrix K J ℝ) :
    (∑ k, ∑ i, distSq (A k i) (V k)) =
    (∑ k, energy (A k)) + Fintype.card I * ∑ k, distSq (compress A k) (V k) := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => slice_loss (A k) (V k)

/-- The row averages are the unique minimizer, even for noncollapsed data. -/
theorem best_rows (A : K → I → J → ℝ) (V : Matrix K J ℝ) :
    (∑ k, energy (A k)) ≤ (∑ k, ∑ i, distSq (A k i) (V k)) ∧
    ((∑ k, ∑ i, distSq (A k i) (V k)) = (∑ k, energy (A k)) ↔ V = compress A) := by
  rw [projection_loss]
  have hn : (0 : ℝ) < Fintype.card I := by positivity
  have hp (k : K) : 0 ≤ distSq (compress A k) (V k) := sq_nonneg _
  refine ⟨le_add_of_nonneg_right (mul_nonneg hn.le (sum_nonneg fun k _ => hp k)), ?_⟩
  rw [add_eq_left, mul_eq_zero, or_iff_right hn.ne', sum_eq_zero_iff_of_nonneg (fun k _ => hp k)]
  simp only [distSq, sq_zero, mem_univ, forall_const, sub_eq_zero]
  constructor
  · intro h
    ext k j
    exact (h k j).symm
  · intro h
    rw [h]
    exact fun _ _ => rfl

/-- Further replacing all context means by one fixed vector costs the
between-context scatter multiplied by the number of rows. -/
theorem constant_loss [Nonempty K] (A : K → I → J → ℝ) (v : J → ℝ) :
    (∑ k, ∑ i, distSq (A k i) v) = (∑ k, energy (A k)) +
      Fintype.card I * (energy (compress A) + Fintype.card K *
        distSq (fun j => mean (fun k => compress A k j)) v) := by
  rw [← slice_loss (compress A)]
  exact projection_loss A (Matrix.of fun _ => v)

private theorem zero_rows {S : Type} [Fintype S] [Nonempty S] (X : S → J → ℝ) :
    energy X = 0 ↔ ∀ i i', X i = X i' := by
  let T := fun _ : Unit => X
  simpa [T] using (energy_iff T).trans (fixed_iff T)

/-- Two separate tests characterize the existence of one vector shared
by all rows at all contexts. -/
theorem constant_iff [Nonempty K] (A : K → I → J → ℝ) :
    (∀ k, energy (A k) = 0) ∧ energy (compress A) = 0 ↔
    ∃ v : J → ℝ, ∀ k i, A k i = v := by
  rw [energy_iff, zero_rows (compress A)]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨k₀⟩ := ‹Nonempty K›
    refine ⟨compress A k₀, fun k i => ?_⟩
    exact (congrFun (congrFun ha.symm k) i).trans (hb k k₀)
  · rintro ⟨v,h⟩
    have he : A = fun _ _ => v := by funext k i; exact h k i
    rw [fixed_iff, he]
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

end Projection

section LastLayer
variable [Fintype K] [Fintype J] [Nonempty J]

omit [Fintype K] in
private theorem zero_sum_rank (Y : Matrix K J ℝ) (h : ∀ k, ∑ j, Y k j = 0) :
    Y.rank < Fintype.card J := by
  have hn : (fun _ : J => (1 : ℝ)) ≠ 0 := by
    obtain ⟨j⟩ := ‹Nonempty J›
    intro e
    exact one_ne_zero (congrFun e j)
  have hk : (fun _ : J => (1 : ℝ)) ∈ LinearMap.ker Y.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext k
    change (∑ j, Y k j * 1) = 0
    simpa using h k
  have hp : Module.finrank ℝ (LinearMap.ker Y.mulVecLin) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero.mp h0] at hk
    exact hn hk
  have he := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [Module.finrank_pi] at he
  rw [← Matrix.finrank_range_mulVecLin]
  omega

/-- Across-context variation after a fixed final affine normalization.
The rows before the affine map have zero sum. Gains may vanish. -/
theorem gain_rank [Nonempty K] (Y : K → J → ℝ) (γ β : J → ℝ)
    (h : ∀ k, ∑ j, Y k j = 0) :
    (Matrix.of (centerRows (fun k j => Y k j * γ j + β j))).rank < Fintype.card J := by
  classical
  let Z := Matrix.of (centerRows Y)
  have hz (k) : ∑ j, Z k j = 0 := by
    simp only [Z, of_apply, centerRows, center, mean, sum_sub_distrib, ← sum_div, h]
    rw [sum_comm]
    simp [h]
  have he : Matrix.of (centerRows (fun k j => Y k j * γ j + β j)) = Z * diagonal γ := by
    have hn : (Fintype.card K : ℝ) ≠ 0 := by positivity
    ext k j
    simp only [mul_diagonal, Z, of_apply, centerRows, center, mean,
      sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    field_simp
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans_lt (zero_sum_rank Z hz)

end LastLayer

section Powers

/-- Rank factorization with inverses on the intermediate space,
including the zero-dimensional case. -/
private theorem factors [Fintype K] [Fintype J] (B : Matrix K J ℝ) :
    ∃ (L : Matrix K (Fin B.rank) ℝ) (R : Matrix (Fin B.rank) J ℝ)
      (P : Matrix (Fin B.rank) K ℝ) (Q : Matrix J (Fin B.rank) ℝ),
      L * R = B ∧ P * B * Q = 1 := by
  classical
  let f := B.mulVecLin
  let e : LinearMap.range f ≃ₗ[ℝ] (Fin B.rank → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [f, Matrix.finrank_range_mulVecLin])
  let l := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let r := e.toLinearMap.comp f.rangeRestrict
  have hl : Function.Injective l := (LinearMap.range f).injective_subtype.comp e.symm.injective
  have hr : Function.Surjective r := e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨p,hp⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  obtain ⟨q,hq⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  have hlr : l.comp r = f := by
    ext x
    simp [l, r]
  have hB : LinearMap.toMatrix' l * LinearMap.toMatrix' r = B := by
    rw [← LinearMap.toMatrix'_comp, hlr, show f = B.mulVecLin from rfl,
        Matrix.toMatrix'_mulVecLin]
  refine ⟨_, _, LinearMap.toMatrix' p, LinearMap.toMatrix' q, hB, ?_⟩
  refine (congrArg (fun M : Matrix K J ℝ =>
    LinearMap.toMatrix' p * M * LinearMap.toMatrix' q) hB.symm).trans ?_
  rw [← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp, hp,
    LinearMap.toMatrix'_id, Matrix.one_mul, ← LinearMap.toMatrix'_comp,
    hq, LinearMap.toMatrix'_id]

/-- A tensor power regrouped into one word on each matrix index. -/
def matrixPower (B : Matrix K J ℝ) (n : ℕ) : Matrix (Fin n → K) (Fin n → J) ℝ :=
  Matrix.of fun k j => ∏ t, B (k t) (j t)

private theorem power_mul [Fintype I] (L : Matrix K I ℝ) (R : Matrix I J ℝ) (n : ℕ) :
    matrixPower (L * R) n = matrixPower L n * matrixPower R n := by
  ext k j
  simp only [matrixPower, of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => I) (fun t i => L (k t) i * R i (j t))]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

private theorem power_id [DecidableEq I] (n : ℕ) :
    matrixPower (1 : Matrix I I ℝ) n = 1 := by
  ext i j
  simp [matrixPower, Matrix.one_apply, prod_ite_zero, funext_iff]

theorem matrix_rank_pow [Fintype K] [Fintype J] (B : Matrix K J ℝ) (n : ℕ) :
    (matrixPower B n).rank = B.rank ^ n := by
  obtain ⟨L,R,P,Q,hl,hr⟩ := factors B
  apply le_antisymm
  · have h := (Matrix.rank_mul_le_left (matrixPower L n) (matrixPower R n)).trans
        (Matrix.rank_le_card_width _)
    rw [← power_mul, hl] at h
    simpa [Fintype.card_fun] using h
  · have h := (Matrix.rank_mul_le_left (matrixPower P n * matrixPower B n)
      (matrixPower Q n)).trans (Matrix.rank_mul_le_right _ _)
    rw [← power_mul, ← power_mul, hr, power_id, Matrix.rank_one] at h
    simpa [Fintype.card_fun] using h

open scoped Kronecker in
/-- Repeating a bilinear coefficient on n independent probe rows multiplies
its exact matrix rank by n, including the zero-rank case. -/
theorem repeated_rank [Fintype K] [Fintype J] (B : Matrix K J ℝ) (n : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B).rank = n * B.rank := by
  obtain ⟨L,R,P,Q,hl,hr⟩ := factors B
  let Iₙ := (1 : Matrix (Fin n) (Fin n) ℝ)
  apply le_antisymm
  · have h := (Matrix.rank_mul_le_left (Iₙ ⊗ₖ L) (Iₙ ⊗ₖ R)).trans
        (Matrix.rank_le_card_width _)
    rw [← mul_kronecker_mul, hl] at h
    simpa [Iₙ] using h
  · have h := (Matrix.rank_mul_le_left ((Iₙ ⊗ₖ P) * (Iₙ ⊗ₖ B))
      (Iₙ ⊗ₖ Q)).trans (Matrix.rank_mul_le_right _ _)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hr] at h
    simpa [Iₙ, one_kronecker_one, Matrix.rank_one] using h

end Powers

/-- Sums of r pure three-factor tensors. Terms may vanish. -/
def HasTerms (A : K → I → J → ℝ) (r : ℕ) : Prop :=
  ∃ (X : Matrix K (Fin r) ℝ) (Y : Matrix I (Fin r) ℝ) (Z : Matrix (Fin r) J ℝ),
    ∀ k i j, A k i j = ∑ s, X k s * Y i s * Z s j

def tensorRank (A : K → I → J → ℝ) := sInf {r : ℕ | HasTerms A r}

/-- A matrix decomposition lifts by inserting the all-ones vector.
Reading any one row takes every tensor decomposition back to a matrix one. -/
theorem expanded_rank [Nonempty I] [Fintype K] [Fintype J] (B : Matrix K J ℝ) :
    tensorRank (expand I B) = B.rank := by
  obtain ⟨L,R,_,_,h,_⟩ := factors B
  have upper : HasTerms (expand I B) B.rank := by
    refine ⟨L, Matrix.of (fun _ _ => 1), R, fun k _ j => ?_⟩
    change B k j = _
    simpa only [Matrix.mul_apply, of_apply, mul_one] using congrArg (fun M => M k j) h.symm
  refine le_antisymm (Nat.sInf_le (s := {r | HasTerms (expand I B) r}) upper)
    (le_csInf ⟨_, upper⟩ ?_)
  rintro n ⟨X,Y,Z,he⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  let W : Matrix K (Fin n) ℝ := Matrix.of fun k s => X k s * Y i s
  have hw : B = W * Z := by ext k j; exact he k i j
  rw [hw]
  exact (Matrix.rank_mul_le_left W Z).trans
    ((Matrix.rank_le_card_width W).trans_eq (Fintype.card_fin n))

def tensorPower (A : K → I → J → ℝ) (n : ℕ) :
    (Fin n → K) → (Fin n → I) → (Fin n → J) → ℝ :=
  fun k i j => ∏ t, A (k t) (i t) (j t)

variable [Fintype I] [Nonempty I] [Fintype K] [Fintype J]

theorem family_rank (A : K → I → J → ℝ) (h : ∀ k i i', A k i = A k i') :
    tensorRank A = (compress A).rank :=
  (congrArg tensorRank ((fixed_iff A).mpr h).symm).trans (expanded_rank (compress A))

theorem power_rank (A : K → I → J → ℝ) (h : ∀ k i i', A k i = A k i') (n : ℕ) :
    tensorRank (tensorPower A n) = (compress A).rank ^ n := by
  have he : tensorPower A n = expand (Fin n → I) (matrixPower (compress A) n) :=
    congrArg (fun T => tensorPower T n) ((fixed_iff A).mpr h).symm
  rw [he, expanded_rank, matrix_rank_pow]

/-- Rank after regrouping copies by site. The roots are constant for
positive copy counts, also when every matrix in the family vanishes. -/
theorem rank_limit (A : K → I → J → ℝ) (h : ∀ k i i', A k i = A k i') :
    Tendsto (fun n : ℕ => (tensorRank (tensorPower A n) : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 ((compress A).rank : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [power_rank A h, Nat.cast_pow, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
end PLDR.CommonRows
