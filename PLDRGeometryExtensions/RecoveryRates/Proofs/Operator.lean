module
public import Proofs.Triangular
public import SpectralCore.Spectrum

@[expose] public section
noncomputable section
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

open PLGACompression PLGASelection
def fro (M : Matrix I J ℝ) := Real.sqrt (mass M)

lemma fro_nonneg (M : Matrix I J ℝ) : 0 ≤ fro M := Real.sqrt_nonneg _
lemma fro_sq (M : Matrix I J ℝ) : fro M ^ 2 = mass M := Real.sq_sqrt (mass_nonneg _)
lemma fro_transpose (M : Matrix I J ℝ) : fro Mᵀ = fro M := by
  unfold fro mass
  congr 1
  exact sum_comm

lemma fro_add (A B : Matrix I J ℝ) : fro (A+B) ≤ fro A + fro B := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun x : J × I => A x.2 x.1)
    (fun x : J × I => B x.2 x.1)
  simp only [Fintype.sum_prod_type] at hc
  let z := ∑ j, ∑ i, A i j * B i j
  have hz : z ≤ fro A * fro B := by
    apply le_of_sq_le_sq _ (mul_nonneg (fro_nonneg _) (fro_nonneg _))
    rw [mul_pow,fro_sq,fro_sq]
    exact hc
  apply le_of_sq_le_sq _ (add_nonneg (fro_nonneg _) (fro_nonneg _))
  rw [add_sq,fro_sq,fro_sq,fro_sq]
  have e : mass (A+B) = mass A + 2*z + mass B := by
    simp [mass,z,add_sq,sum_add_distrib,mul_assoc,mul_sum]
  rw [e];linarith

lemma fro_sum (X : T → Matrix I J ℝ) :
    fro (∑ i, X i) ≤ ∑ i, fro (X i) := by
  suffices ∀ s : Finset T, fro (∑ i ∈ s, X i) ≤ ∑ i ∈ s, fro (X i) from this _
  intro s
  induction s using Finset.induction with
  | empty => simp [fro,mass]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (fro_add _ _).trans (add_le_add_right ih _)

variable [DecidableEq I] [DecidableEq J] [DecidableEq O]

omit [DecidableEq O] in
lemma op_nn (A : Matrix O I ℝ) : 0 ≤ op A := Real.sqrt_nonneg _

omit [DecidableEq O] in
lemma op_sq (A : Matrix O I ℝ) : op A^2 = topSq A := Real.sq_sqrt (top_nonneg _)

lemma op_flip_le (A : Matrix O I ℝ) : op A ≤ op Aᵀ := by
  apply le_of_sq_le_sq _ (op_nn _)
  rw [op_sq,op_sq]
  rcases isEmpty_or_nonempty I with hi|hi
  · simpa [topSq] using top_nonneg Aᵀ
  obtain ⟨x,hx,he⟩ := attained A
  rcases (top_nonneg A).eq_or_lt with h|h
  · rw [← h]; exact top_nonneg _
  have ht := upper Aᵀ (A *ᵥ x)
  have hc := sum_mul_sq_le_sq_mul_sq univ x (Aᵀ *ᵥ A *ᵥ x)
  simp only [pow_two] at hc
  change (x ⬝ᵥ (Aᵀ *ᵥ A *ᵥ x)) * (x ⬝ᵥ (Aᵀ *ᵥ A *ᵥ x)) ≤ sizeSq x * actionSq Aᵀ (A *ᵥ x) at hc
  rw [hx,one_mul] at hc
  have hp : x ⬝ᵥ (Aᵀ *ᵥ A *ᵥ x) = topSq A := by rw [mulVec_mulVec,act,he]
  rw [hp] at hc
  change _ ≤ _ * actionSq A x at ht
  rw [he] at ht
  exact le_of_mul_le_mul_right (hc.trans ht) h

lemma op_flip (A : Matrix O I ℝ) : op Aᵀ = op A :=
  le_antisymm (by simpa using op_flip_le Aᵀ) (op_flip_le A)

omit [DecidableEq J] [DecidableEq O] in
lemma fro_pre (A : Matrix O I ℝ) (X : Matrix I J ℝ) :
    fro (A*X) ≤ op A * fro X := by
  apply le_of_sq_le_sq _ (mul_nonneg (op_nn _) (fro_nonneg _))
  rw [mul_pow,fro_sq,fro_sq,op_sq,mass,mass,mul_sum]
  apply sum_le_sum
  intro j _
  simpa only [actionSq,sizeSq,dotProduct,mulVec,Matrix.mul_apply,pow_two] using
    upper A (fun i => X i j)

omit [DecidableEq I] in
lemma fro_post (X : Matrix I J ℝ) (B : Matrix J O ℝ) :
    fro (X*B) ≤ op B * fro X := by
  rw [← fro_transpose,transpose_mul]
  simpa only [fro_transpose,op_flip] using fro_pre Bᵀ Xᵀ

omit [DecidableEq O] in
lemma residual (X Y : Matrix O I ℝ) (b : ℝ)
    (h : ∀ x, sizeSq x = 1 → actionSq X x ≤ b) :
    mass X ≤ Y.rank * b + mass (X-Y) := by
  classical
  obtain ⟨U,v,h1,h2,h3,h4⟩ := diag_basis Y
  have hv : Spectrum Y U v := ⟨h1,h2,h3⟩
  rw [← mass_rotate X U h1,← mass_rotate (X-Y) U h1,Matrix.sub_mul,h4]
  have per (i : I) : colMass (X*U) i ≤ (if v i ≠ 0 then b else 0) +
      colMass (X*U-Y*U) i := by
    by_cases he : v i = 0
    · have hz := (hv.col i).trans he
      have hh (j : O) : (Y*U) j i = 0 :=
        sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz j (mem_univ _))
      simp [he,colMass,hh]
    · rw [ite_eq_left he]
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      have hh := h (fun j => U j i) (by simpa only [sizeSq,dotProduct,Matrix.mul_apply,
        transpose_apply,one_apply_eq] using congrArg (fun M => M i i) h2)
      simpa only [colMass,Matrix.mul_apply,actionSq,sizeSq,mulVec,dotProduct,pow_two] using hh
  have ht := sum_le_sum (s:=univ) fun i _ => per i
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at ht
  exact ht

lemma target_mass (y : T × I → ℝ) :
    mass (fixY (goal T I) y) = Fintype.card I * sizeSq y := by
  simp only [mass,Fintype.sum_prod_type,target_eval,ite_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_ite_eq',mem_univ,ite_true]
  simp [sizeSq,dotProduct,Fintype.sum_prod_type,pow_two]
  left; exact sum_comm

lemma target_op (y : T × I → ℝ) (x : I × I → ℝ) (hx : sizeSq x = 1) :
    actionSq (fixY (goal T I) y) x ≤ sizeSq y := by
  have h (t : T) (i : I) :
      (fixY (goal T I) y *ᵥ x) (t,i) = ∑ j, y (t,j) * x (i,j) := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,target_eval,ite_mul]
  simp only [actionSq,sizeSq,dotProduct,Fintype.sum_prod_type,h,← pow_two] at *
  apply sum_le_sum
  intro t _
  have hh := sum_le_sum (s:=univ) fun i _ => sum_mul_sq_le_sq_mul_sq univ
    (fun j => y (t,j)) (fun j => x (i,j))
  rwa [← mul_sum,hx,mul_one] at hh

end PLGASeparation
