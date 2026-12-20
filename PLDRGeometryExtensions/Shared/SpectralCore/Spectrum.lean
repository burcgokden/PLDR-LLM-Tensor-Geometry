module
public import SpectralCore.Leading

@[expose] public section
noncomputable section
namespace PLGACompression
open Matrix Finset Filter Topology

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
def mass (A : Matrix I J ℝ) := ∑ j, ∑ i, (A i j)^2

lemma mass_nonneg (A : Matrix I J ℝ) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma mass_trace (A : Matrix I J ℝ) : mass A = (Aᵀ * A).trace := by
  simp [mass,Matrix.trace,Matrix.mul_apply,pow_two]

lemma mass_rotate [DecidableEq J] (A : Matrix I J ℝ) (U : Matrix J J ℝ)
    (hu : U * Uᵀ = 1) : mass (A * U) = mass A := by
  rw [mass_trace,mass_trace,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,hu,Matrix.one_mul]

variable [DecidableEq I]

lemma diag_basis (A : Matrix K I ℝ) :
    ∃ (U : Matrix I I ℝ) (v : I → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      (A*U)ᵀ * (A*U) = diagonal v ∧
      A.rank = (univ.filter fun i => v i ≠ 0).card := by
  have h : (Aᵀ*A).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_self A
  let U : Matrix I I ℝ := h.eigenvectorUnitary
  refine ⟨U,h.eigenvalues,?_,?_,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self _
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at e
    simpa [U,Matrix.mul_assoc,Function.comp_def] using e
  · rw [← rank_transpose_mul_self A,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]


/-- Columns index output coordinates. Thus Aᵀ is the output flattening. -/
structure Spectrum (A : Matrix K I ℝ) (U : Matrix I I ℝ) (v : I → ℝ) : Prop where
  right : U * Uᵀ = 1
  left : Uᵀ * U = 1
  gram : (A*U)ᵀ * (A*U) = diagonal v

variable {A : Matrix K I ℝ} {U : Matrix I I ℝ} {v : I → ℝ} {b : ℕ}

def colMass (M : Matrix K I ℝ) (i : I) := ∑ k, (M k i)^2

lemma Spectrum.col (h : Spectrum A U v) (i : I) : colMass (A*U) i = v i := by
  simpa only [colMass,Matrix.mul_apply,transpose_apply,diagonal_apply_eq,← pow_two] using congrArg (fun M => M i i) h.gram

lemma Spectrum.nn (h : Spectrum A U v) (i : I) : 0 ≤ v i := by
  rw [← h.col]; exact sum_nonneg fun _ _ => sq_nonneg _

lemma Spectrum.total (h : Spectrum A U v) : ∑ i, v i = mass A := by
  rw [← mass_rotate A U h.right]
  exact sum_congr rfl fun i _ => (h.col i).symm

lemma Spectrum.mix (h : Spectrum A U v) (V : Matrix I I ℝ) (j : I) :
    colMass (A * V) j = ∑ i, v i * ((Uᵀ * V) i j)^2 := by
  let W := Uᵀ * V
  have hd : (A * V)ᵀ * (A * V) = Wᵀ * diagonal v * W := by
    have e : A * V = A * U * W := by
      unfold W; rw [Matrix.mul_assoc,← Matrix.mul_assoc U,h.right,Matrix.one_mul]
    rw [e,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (A * U)ᵀ,h.gram,Matrix.mul_assoc]
  have he := congrArg (fun M => M j j) hd
  rw [Matrix.mul_assoc] at he
  simp only [Matrix.mul_apply,transpose_apply,diagonal_apply,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true] at he
  unfold colMass
  simp only [pow_two,Matrix.mul_apply,transpose_apply]
  rw [he]
  apply sum_congr rfl
  intro i _
  simp only [W,Matrix.mul_apply,transpose_apply]
  ring

lemma Spectrum.captured (h : Spectrum A U v) (V : Matrix I I ℝ) (hv : V * Vᵀ = 1)
    (hv' : Vᵀ * V = 1) (t s : Finset I) (ht : t.card ≤ b) (hs : Leading v b s) :
    ∑ j ∈ t, colMass (A * V) j ≤ ∑ i ∈ s, v i := by
  let W := Uᵀ * V
  have h1 : W * Wᵀ = 1 := by
    simp only [W,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V Vᵀ,
      hv,Matrix.one_mul,h.left]
  have h2 : Wᵀ * W = 1 := by
    simp only [W,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc U Uᵀ,
      h.right,Matrix.one_mul,hv']
  have col (j : I) : ∑ i, W i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply,← pow_two] using congrArg (fun M => M j j) h2
  simp_rw [h.mix V]
  rw [sum_comm]
  simp only [← mul_sum]
  apply hs.bound h.nn (fun i => ∑ j ∈ t, W i j ^ 2)
  · intro i
    refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) ?_
    exact le_of_eq (by simpa [Matrix.mul_apply,← pow_two] using congrArg (fun M => M i i) h1)
  · rw [sum_comm]
    simp only [col,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast ht

lemma Spectrum.converse (h : Spectrum A U v) {s : Finset I} (hs : Leading v b s)
    (B : Matrix K I ℝ) (hb : B.rank ≤ b) :
    mass A - ∑ i ∈ s, v i ≤ mass (A-B) := by
  classical
  obtain ⟨V,w,hr,hl,he,hk⟩ := diag_basis B
  let t := univ.filter fun i => w i ≠ 0
  have hv : Spectrum B V w := ⟨hr,hl,he⟩
  have hc := h.captured V hr hl t s (hk.symm.le.trans hb) hs
  have hle : ∑ i ∈ tᶜ, colMass (A*V) i ≤ mass (A-B) := by
    rw [← mass_rotate _ V hr,Matrix.sub_mul]
    refine le_trans (b:=∑ i ∈ tᶜ, colMass (A*V - B*V) i) (le_of_eq ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    apply sum_congr rfl
    intro i hi
    have he : colMass (B*V) i = 0 := (hv.col i).trans (by simpa [t] using hi)
    have hz (k : K) : (B*V) k i = 0 :=
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he k (mem_univ _))
    simp [colMass,hz]
  have ht := sum_add_sum_compl t (colMass (A*V))
  change _ + _ = mass (A*V) at ht
  rw [mass_rotate _ V hr] at ht
  linarith

def Factors (B : Matrix K I ℝ) (b : ℕ) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ b ∧
    ∃ (X : Matrix K J ℝ) (Y : Matrix J I ℝ), B = X * Y

lemma Spectrum.attain (h : Spectrum A U v) (s : Finset I) :
    ∃ (X : Matrix I (↥s) ℝ) (Y : Matrix (↥s) I ℝ),
      mass (A - A * X * Y) = mass A - ∑ i ∈ s, v i := by
  let X := U.submatrix id (fun i : ↥s => i.val)
  refine ⟨X,Xᵀ,?_⟩
  have e : Xᵀ * U = (1 : Matrix I I ℝ).submatrix (fun i : ↥s => i.val) id := by
    rw [← h.left]
    ext i j; simp [X,Matrix.mul_apply]
  have aux (k : K) (i : I) : (A * X * Xᵀ * U) k i = if i ∈ s then (A*U) k i else 0 := by
    rw [Matrix.mul_assoc,e,Matrix.mul_apply]
    simp only [submatrix_apply, id_eq, Matrix.one_apply, mul_ite,mul_one,mul_zero]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,sum_eq_single (⟨i,hi⟩ : ↥s)]
      · simp [Matrix.mul_apply,X]
      · intro j _ hj; exact ite_eq_right (fun he => hj (Subtype.ext he))
      · simp
    · rw [ite_eq_right hi]; exact sum_eq_zero fun j _ => ite_eq_right (by rintro he;exact hi (he ▸ j.property))
  rw [← mass_rotate (A - _) U h.right,Matrix.sub_mul,← h.total]
  have col (i : I) : colMass (A * U - A * X * Xᵀ * U) i =
      if i ∈ s then 0 else v i := by
    rw [← h.col]
    by_cases hi : i ∈ s <;> simp [colMass,aux,hi]
  change ∑ i, colMass _ i = _
  simp_rw [col]
  have inv (i : I) : (if i ∈ s then (0:ℝ) else v i) = if i ∉ s then v i else 0 :=
    by by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [inv]
  rw [← sum_filter, show univ.filter (fun i => i ∉ s) = sᶜ by ext; simp]
  exact eq_sub_of_add_eq ((add_comm _ _).trans (sum_add_sum_compl s v))

theorem bottleneck (h : Spectrum A U v) (hm : 0 < mass A) (b : ℕ) :
    ∃ s : Finset I, Leading (fun i => v i / mass A) b s ∧
      (∃ (X : Matrix I (↥s) ℝ) (Y : Matrix (↥s) I ℝ),
        mass (A - A * X * Y) / mass A = 1 - ∑ i ∈ s, v i / mass A) ∧
      ∀ B : Matrix K I ℝ, Factors B b →
        1 - ∑ i ∈ s, v i / mass A ≤ mass (A-B) / mass A := by
  obtain ⟨s,hs⟩ := leading_exists v b
  obtain ⟨X,Y,hXY⟩ := h.attain s
  refine ⟨s,⟨hs.1,fun i hi j hj => div_le_div_of_nonneg_right (hs.2 i hi j hj) hm.le⟩,
    ⟨X,Y,?_⟩,?_⟩
  · rw [hXY,sub_div,div_self hm.ne',sum_div]
  rintro B ⟨J,_,hj,P,Q,rfl⟩
  rw [← sum_div,← div_self hm.ne',← sub_div,div_le_div_iff_of_pos_right hm]
  exact h.converse hs _ ((rank_mul_le_left P Q).trans ((rank_le_card_width P).trans hj))

end PLGACompression
