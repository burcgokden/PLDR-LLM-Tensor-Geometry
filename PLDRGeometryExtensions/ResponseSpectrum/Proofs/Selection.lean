module
public import SpectralCore.Cutoff

@[expose] public section
noncomputable section
namespace PLGASelection
open Matrix Finset Filter Topology
open PLGACompression
variable {I O P : Type} [Fintype I] [Fintype O] [Fintype P] [DecidableEq I]

def stack (J : P → Matrix O I ℝ) (w : P → ℝ) : Matrix (P × O) I ℝ :=
  Matrix.of fun (p,o) i => Real.sqrt (w p) * J p o i

def full (J : P → Matrix O I ℝ) := stack J (fun _ => 1)

def G (J : P → Matrix O I ℝ) (v : I → ℝ) (k : ℕ) :=
  sInf {g : ℝ | ∃ s : Finset P, s.card = k ∧ g = ∑ i ∈ s, actionSq (J i) v}

omit [DecidableEq I] [Fintype P] in
lemma G_le (J : P → Matrix O I ℝ) (v : I → ℝ) (s : Finset P) :
    G J v s.card ≤ ∑ i ∈ s, actionSq (J i) v := by
  refine csInf_le ⟨0,?_⟩ ⟨s,rfl,rfl⟩
  rintro _ ⟨t,_,rfl⟩
  exact sum_nonneg fun _ _ => size_nn _

omit [DecidableEq I] in
theorem smallest (J : P → Matrix O I ℝ) (v : I → ℝ) {k : ℕ} (hk : k ≤ Fintype.card P) :
    ∃ s : Finset P, s.card = k ∧ G J v k = ∑ i ∈ s, actionSq (J i) v ∧
      ∀ i ∈ s, ∀ j ∉ s, actionSq (J i) v ≤ actionSq (J j) v := by
  classical
  obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s:=(univ : Finset P)) (by simpa using hk)
  let S := univ.filter fun s : Finset P => s.card = k
  obtain ⟨s,hs,h⟩ := exists_min_image S (fun s => ∑ i ∈ s, actionSq (J i) v)
    ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have hc := (mem_filter.mp hs).2
  refine ⟨s,hc,le_antisymm (hc ▸ G_le J v s) ?_,?_⟩
  · unfold G
    refine le_csInf ⟨_,s,hc,rfl⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    exact h t (by simp [S,ht])
  · intro i hi j hj
    have hn : j ∉ s.erase i := fun hh => hj (mem_of_mem_erase hh)
    have hh := h (insert j (s.erase i)) (by
      simp only [S,mem_filter,mem_univ,true_and,card_insert_of_notMem hn,card_erase_add_one hi,hc])
    rw [sum_insert hn,← add_sum_erase s (fun i => actionSq (J i) v) hi] at hh
    linarith

omit [DecidableEq I] in
lemma stack_sq (J : P → Matrix O I ℝ) (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) (x : I → ℝ) :
    actionSq (stack J w) x = ∑ i, w i * actionSq (J i) x := by
  have h (i : P) (o : O) : (stack J w *ᵥ x) (i,o) = Real.sqrt (w i) * (J i *ᵥ x) o := by
    simp [stack,mulVec,dotProduct,mul_sum,mul_assoc]
  simp only [actionSq,sizeSq,dotProduct,Fintype.sum_prod_type,h,← pow_two,mul_pow,
    Real.sq_sqrt (hw _),mul_sum]

omit [DecidableEq I] in
lemma full_sq (J : P → Matrix O I ℝ) (x : I → ℝ) :
    actionSq (full J) x = ∑ i, actionSq (J i) x := by
  simp [full,stack_sq J _ (fun _ => zero_le_one)]

variable [DecidableEq P]

def select (J : P → Matrix O I ℝ) (s : Finset P) :=
  stack J (fun i => if i ∈ s then 1 else 0)

omit [DecidableEq I] in
lemma select_sq (J : P → Matrix O I ℝ) (s : Finset P) (x : I → ℝ) :
    actionSq (select J s) x = ∑ i ∈ s, actionSq (J i) x := by
  unfold select
  rw [stack_sq _ _ (fun i => by split <;> simp)]
  simp [ite_mul]

theorem deletion (J : P → Matrix O I ℝ) (v : I → ℝ) (hv : sizeSq v = 1)
    (τ : ℝ) {k : ℕ} (s : Finset P) (hk : k ≤ s.card) :
    numerical (select J s) τ ≤ above (full J) (τ^2 * G J v k) := by
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq hk
  have he : G J v k ≤ topSq (select J s) := by
    rw [← hc]
    refine (G_le J v t).trans ?_
    have h := upper (select J s) v
    rw [hv,mul_one,select_sq] at h
    exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => size_nn _)).trans h
  rw [numerical,← zero_add (above (full J) _),← rank_zero (m:=I) (n:=I) (R:=ℝ)]
  apply comparison
  · simp
  intro x _ hx
  refine le_trans ?_ (hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (size_nn _)))
  rw [select_sq,full_sq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => size_nn _

def heavy (J : P → Matrix O I ℝ) (s : Finset P) := ∑ i ∈ s, (J i)ᵀ * J i

omit [DecidableEq I] [DecidableEq P] [Fintype P] in
lemma heavy_sq (J : P → Matrix O I ℝ) (s : Finset P) (x : I → ℝ) :
    x ⬝ᵥ heavy J s *ᵥ x = ∑ i ∈ s, actionSq (J i) x := by
  simp only [heavy,sum_mulVec,dotProduct_sum,act]

omit [DecidableEq I] [Fintype P] in
lemma heavy_rank (J : P → Matrix O I ℝ) {b : ℕ} (hb : ∀ i, (J i).rank ≤ b) (s : Finset P) :
    (heavy J s).rank ≤ s.card * b := by
  induction s using Finset.induction with
  | empty => simp [heavy]
  | @insert i s hi ih =>
    rw [heavy,sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card*b)]
    exact (rank_plus ((J i)ᵀ*J i) (heavy J s)).trans (Nat.add_le_add ((rank_mul_le_right (J i)ᵀ (J i)).trans (hb i)) ih)

theorem weighted (J : P → Matrix O I ℝ) (v : I → ℝ) (hv : sizeSq v = 1)
    (τ : ℝ) {b : ℕ} (hb : ∀ i, (J i).rank ≤ b) (w : P → ℝ) (hw : ∀ i, 0 ≤ w i)
    (l : ℕ) (hl : l < Fintype.card P) :
    numerical (stack J w) τ ≤ l*b + above (full J) (τ^2 * G J v (l+1)) := by
  obtain ⟨s,hs,hs'⟩ := leading_exists w l
  rw [min_eq_left hl.le] at hs
  have hn : sᶜ.Nonempty := by rw [← card_pos,card_compl,hs];omega
  obtain ⟨j,hj,hmax⟩ := exists_max_image sᶜ w hn
  have hj' := mem_compl.mp hj
  have hcard : (insert j s).card = l+1 := by rw [card_insert_of_notMem hj',hs]
  have hu : w j * G J v (l+1) ≤ topSq (stack J w) := by
    rw [← hcard,mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (G_le J v (insert j s)) (hw j)) ?_
    rw [sum_mul]
    have ht := upper (stack J w) v
    rw [hv,mul_one,stack_sq J w hw] at ht
    refine le_trans (b:=∑ i ∈ insert j s, w i * actionSq (J i) v) (sum_le_sum ?_)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hw i) (size_nn _))).trans ht)
    intro i hi
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (size_nn _)
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    · exact hs' i hi j hj'
  refine le_trans (b:=(heavy J s).rank + above (full J) (τ^2 * G J v (l+1))) ?_
    (Nat.add_le_add_right (by simpa [hs] using heavy_rank J hb s) _)
  apply comparison
  · intro x;rw [heavy_sq];exact sum_nonneg fun _ _ => size_nn _
  intro x hx he
  rw [heavy_sq] at hx
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => show 0 ≤ actionSq (J i) x from size_nn _)).mp hx
  rw [stack_sq J w hw]
  calc
    _ ≤ w j * actionSq (full J) x := by
      rw [full_sq,mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · rw [hz i hi,mul_zero,mul_zero]
      · exact mul_le_mul_of_nonneg_right (hmax i (mem_compl.mpr hi)) (size_nn _)
    _ ≤ w j * (τ^2 * G J v (l+1) * sizeSq x) := mul_le_mul_of_nonneg_left he (hw _)
    _ = τ^2 * (w j * G J v (l+1)) * sizeSq x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (size_nn _)

omit [DecidableEq P] in
theorem zero_stack (A : Matrix O I ℝ) (hz : A = 0) (τ : ℝ) : numerical A τ = 0 := by
  have ha (i : I) : eigen A i = 0 := by
    obtain ⟨x,_,he⟩ := eigen_unit A i
    rw [← he,hz];simp [actionSq,sizeSq]
  have h := mul_nonneg (sq_nonneg τ) (top_nonneg A)
  simp [numerical,above,ha,not_lt.mpr h]

omit [DecidableEq P] in
theorem repetitions (J : P → Matrix O I ℝ) (r : P → ℕ) (τ : ℝ) :
    numerical (full (fun i : Σ p, Fin (r p) => J i.1)) τ =
      numerical (stack J (fun p => (r p : ℝ))) τ := by
  let A := full (fun i : Σ p, Fin (r p) => J i.1)
  let B := stack J (fun p => (r p : ℝ))
  have hh : Aᵀ * A = Bᵀ * B := by
    ext i j
    simp only [A,B,full,stack,Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,
      Matrix.of_apply,Real.sqrt_one,one_mul,Fintype.sum_sigma,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro o _
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
  have he : eigen A = eigen B := by
    unfold eigen
    exact congrArg (fun X : {M : Matrix I I ℝ // M.IsHermitian} => X.property.eigenvalues)
      (show (⟨_,herm A⟩ : {M : Matrix I I ℝ // M.IsHermitian}) = ⟨_,herm B⟩ from Subtype.ext hh)
  change numerical A τ = numerical B τ
  simp only [numerical,above,topSq,he]
  rfl

end PLGASelection
