module
public import SpectralCore.Leading

@[expose] public section
noncomputable section
namespace PLGASelection
open Matrix Finset Filter Topology
open PLGACompression
variable {I O P : Type} [Fintype I] [Fintype O] [Fintype P] [DecidableEq I]

def sizeSq (x : I → ℝ) := x ⬝ᵥ x

def actionSq (A : Matrix O I ℝ) (x : I → ℝ) := sizeSq (A *ᵥ x)

omit [Fintype I] [DecidableEq I] in
theorem herm (A : Matrix O I ℝ) : (Aᵀ*A).IsHermitian := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_conjTranspose_mul_self A

def eigen (A : Matrix O I ℝ) := (herm A).eigenvalues

def above (A : Matrix O I ℝ) (t : ℝ) : ℕ := (univ.filter fun i => t < eigen A i).card

def topSq (A : Matrix O I ℝ) :=
  (insert (0:ℝ) (univ.image (eigen A))).max' (by simp)

def op (A : Matrix O I ℝ) := Real.sqrt (topSq A)
def numerical (A : Matrix O I ℝ) (τ : ℝ) := above A (τ^2 * topSq A)

def basis (A : Matrix O I ℝ) : Matrix I I ℝ := (herm A).eigenvectorUnitary

lemma orth (A : Matrix O I ℝ) : basis A * (basis A)ᵀ = 1 ∧ (basis A)ᵀ * basis A = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact ⟨Unitary.coe_mul_star_self (herm A).eigenvectorUnitary,
    Unitary.coe_star_mul_self (herm A).eigenvectorUnitary⟩

lemma diag (A : Matrix O I ℝ) :
    (A*basis A)ᵀ * (A*basis A) = diagonal (eigen A) := by
  have e := (herm A).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at e
  simpa [basis,eigen,Matrix.mul_assoc,Function.comp_def] using e

omit [DecidableEq I] [Fintype O] in
lemma size_nn (x : I → ℝ) : 0 ≤ sizeSq x := sum_nonneg fun i _ => mul_self_nonneg (x i)

omit [DecidableEq I] in
lemma act (A : Matrix O I ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = actionSq A x := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose];rfl

lemma in_basis (A : Matrix O I ℝ) (x : I → ℝ) :
    actionSq A (basis A *ᵥ x) = ∑ i, eigen A i * (x i)^2 := by
  rw [show actionSq A (basis A *ᵥ x) = actionSq (A*basis A) x by
    simp only [actionSq,mulVec_mulVec],← act,diag]
  simp [dotProduct,mulVec,diagonal_apply,ite_mul,pow_two,mul_left_comm]

lemma isom (A : Matrix O I ℝ) (x : I → ℝ) :
    sizeSq (basis A *ᵥ x) = sizeSq x := by
  change actionSq (basis A) x = _
  rw [← act,(orth A).2,Matrix.one_mulVec];rfl

lemma coords (A : Matrix O I ℝ) (x : I → ℝ) :
    basis A *ᵥ ((basis A)ᵀ *ᵥ x) = x := by rw [mulVec_mulVec,(orth A).1,one_mulVec]

lemma eigen_unit (A : Matrix O I ℝ) (i : I) :
    ∃ x, sizeSq x = 1 ∧ actionSq A x = eigen A i := by
  let x := fun j => if i=j then (1:ℝ) else 0
  refine ⟨basis A *ᵥ x,?_,?_⟩
  · rw [isom]; simp [sizeSq,dotProduct,x]
  · rw [in_basis]; simp [x,ite_pow]

lemma top_nonneg (A : Matrix O I ℝ) : 0 ≤ topSq A :=
  le_max' _ _ (mem_insert_self _ _)

lemma upper (A : Matrix O I ℝ) (x : I → ℝ) :
    actionSq A x ≤ topSq A * sizeSq x := by
  suffices ∀ y, actionSq A (basis A *ᵥ y) ≤ topSq A * sizeSq (basis A *ᵥ y) by
    simpa only [coords] using this ((basis A)ᵀ *ᵥ x)
  intro y
  rw [in_basis,isom,sizeSq,dotProduct,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← pow_two]
  exact mul_le_mul_of_nonneg_right (le_max' _ _ (mem_insert_of_mem
    (mem_image_of_mem _ (mem_univ i)))) (sq_nonneg _)

lemma attained (A : Matrix O I ℝ) [Nonempty I] :
    ∃ x, sizeSq x = 1 ∧ actionSq A x = topSq A := by
  rcases mem_insert.mp (max'_mem (insert (0:ℝ) (univ.image (eigen A))) (by simp)) with h|h
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨x,hx,_⟩ := eigen_unit A i
    refine ⟨x,hx,le_antisymm (by simpa [hx] using upper A x) ?_⟩
    change topSq A = 0 at h
    rw [h];exact size_nn _
  · obtain ⟨i,_,hi⟩ := mem_image.mp h
    rw [show topSq A = eigen A i from hi.symm]
    exact eigen_unit A i

def mask (A : Matrix O I ℝ) (s : Finset I) :=
  diagonal (fun i => if i ∈ s then (1:ℝ) else 0) * (basis A)ᵀ

lemma mask_rank (A : Matrix O I ℝ) (s : Finset I) : (mask A s).rank ≤ s.card := by
  unfold mask
  apply (rank_mul_le_left _ _).trans
  rw [rank_diagonal,Fintype.card_subtype]
  simp

lemma masked (A : Matrix O I ℝ) (s : Finset I) (x : I → ℝ)
    (h : mask A s *ᵥ x = 0) (i : I) (hi : i ∈ s) : ((basis A)ᵀ *ᵥ x) i = 0 := by
  rw [mask,← mulVec_mulVec] at h
  simpa [mulVec,dotProduct,diagonal_apply,hi,ite_mul] using congrFun h i

def high (A : Matrix O I ℝ) (t : ℝ) := univ.filter fun i => t < eigen A i

lemma low_rayleigh (A : Matrix O I ℝ) (t : ℝ) (x : I → ℝ)
    (hx : mask A (high A t) *ᵥ x = 0) : actionSq A x ≤ t * sizeSq x := by
  let y := (basis A)ᵀ *ᵥ x
  rw [← coords A x,in_basis,isom,sizeSq,dotProduct,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← pow_two]
  by_cases h : t < eigen A i
  · rw [masked A _ x hx i (by simp [high,h])];simp
  · exact mul_le_mul_of_nonneg_right (not_lt.mp h) (sq_nonneg _)

lemma high_rayleigh (A : Matrix O I ℝ) (t : ℝ) (x : I → ℝ)
    (hx : mask A (high A t)ᶜ *ᵥ x = 0) (h0 : x ≠ 0) : t * sizeSq x < actionSq A x := by
  let y := (basis A)ᵀ *ᵥ x
  have he : ∃ i, y i ≠ 0 := by
    by_contra! h
    have e : (basis A)ᵀ *ᵥ x = 0 := funext h
    exact h0 (by rw [← coords A x,e,mulVec_zero])
  rw [← coords A x,in_basis,isom,sizeSq,dotProduct,mul_sum]
  apply sum_lt_sum
  · intro i _
    rw [← pow_two]
    by_cases h : t < eigen A i
    · exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
    · rw [masked A _ x hx i (by simp [high,not_lt.mp h])];simp
  · obtain ⟨i,hi⟩ := he
    have h : t < eigen A i := by
      by_contra h;exact hi (masked A _ x hx i (by simp [high,not_lt.mp h]))
    refine ⟨i,mem_univ _,?_⟩
    rw [← pow_two]
    exact mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hi)

omit [DecidableEq I] [Fintype O] in
lemma rank_plus (M N : Matrix O I ℝ) : (M+N).rank ≤ M.rank + N.rank := by
  simp only [← finrank_range_mulVecLin]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by simp [mulVecLin_add]⟩

lemma comparison {K : Type} [Fintype K] (A : Matrix O I ℝ) (B : Matrix K I ℝ)
    (F : Matrix I I ℝ) (t u : ℝ) (hf : ∀ x, 0 ≤ x ⬝ᵥ F *ᵥ x)
    (h : ∀ x, x ⬝ᵥ F *ᵥ x = 0 → actionSq B x ≤ u * sizeSq x →
      actionSq A x ≤ t * sizeSq x) :
    above A t ≤ F.rank + above B u := by
  let X := mask A (high A t)ᶜ
  let Y := mask B (high B u)
  let M := Xᵀ * X + Yᵀ * Y + F
  have hinj (x : I → ℝ) (hx : M *ᵥ x = 0) : x = 0 := by
    have he : x ⬝ᵥ M *ᵥ x = 0 := by rw [hx,dotProduct_zero]
    simp only [M,add_mulVec,dotProduct_add,act,actionSq] at he
    have hx' := size_nn (X *ᵥ x)
    have hy' := size_nn (Y *ᵥ x)
    have hf' := hf x
    have h0 : X *ᵥ x = 0 := dotProduct_self_eq_zero.mp (show sizeSq (X *ᵥ x) = 0 by linarith)
    have h1 : Y *ᵥ x = 0 := dotProduct_self_eq_zero.mp (show sizeSq (Y *ᵥ x) = 0 by linarith)
    by_contra hn
    exact (high_rayleigh A t x h0 hn).not_ge (h x (by linarith) (low_rayleigh B u x h1))
  have hr : M.rank = Fintype.card I := by
    apply rank_of_isUnit
    apply mulVec_injective_iff_isUnit.mp
    intro x y hxy
    exact sub_eq_zero.mp (hinj _ (by rw [mulVec_sub,hxy,sub_self]))
  have ha : (Xᵀ*X).rank ≤ Fintype.card I - above A t :=
    (rank_mul_le_right _ _).trans ((mask_rank _ _).trans_eq (card_compl _))
  have hb : (Yᵀ*Y).rank ≤ above B u := (rank_mul_le_right _ _).trans (mask_rank _ _)
  have hh : M.rank ≤ (Xᵀ*X).rank + (Yᵀ*Y).rank + F.rank :=
    (rank_plus _ _).trans (Nat.add_le_add_right (rank_plus _ _) _)
  have : above A t ≤ Fintype.card I := card_le_univ _
  omega

theorem inverse_bound [DecidableEq O] (A : Matrix O I ℝ) {τ : ℝ} (ht : 0 < τ)
    (hr : numerical A τ < Fintype.card I) (L : Matrix I O ℝ) (hl : L * A = 1) :
    1/τ ≤ op L * op A := by
  have he : ∃ i, eigen A i ≤ τ^2 * topSq A := by
    by_contra! hn
    simp [numerical,above,hn] at hr
  obtain ⟨i,hi⟩ := he
  obtain ⟨x,hx,h⟩ := eigen_unit A i
  have h1 := upper L (A *ᵥ x)
  rw [actionSq,mulVec_mulVec,hl,one_mulVec,hx,← actionSq,h] at h1
  have hl' := top_nonneg L
  have ha := top_nonneg A
  rw [div_le_iff₀ ht]
  refine le_of_sq_le_sq ?_ (by unfold op;positivity)
  rw [one_pow,mul_pow,mul_pow,op,op,Real.sq_sqrt hl',Real.sq_sqrt ha]
  linarith only [h1,mul_le_mul_of_nonneg_left hi hl']

end PLGASelection
