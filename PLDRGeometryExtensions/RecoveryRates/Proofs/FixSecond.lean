module
public import Proofs.Interpolation

@[expose] public section
noncomputable section
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

abbrev W (d N : ℕ) := Fin N → Index d
abbrev Outputs (d N : ℕ) := Fin N → Cell d

def goal (T I : Type) [DecidableEq T] [DecidableEq I] :=
  token T (1 : Matrix (I × I) (I × I) ℝ)

def converts [DecidableEq I] (X : Matrix ((T × I) × (T × I)) O ℝ)
    (A : J → Matrix (T × I) (T × I) ℝ) (B : Matrix (T × I) (T × I) ℝ)
    (L : J → Matrix O (I × I) ℝ) : Prop :=
  ∑ j, kronecker (A j) B * X * L j = goal T I

def fixY (X : Matrix (I × I) O ℝ) (y : I → ℝ) : Matrix I O ℝ :=
  Matrix.of fun i o => ∑ j, y j * X (i,j) o

omit [Fintype O] in
lemma evaluate (X : Matrix (I × I) O ℝ) (A B : Matrix I I ℝ)
    (y : I → ℝ) : fixY (kronecker A B * X) y = A * fixY X (Bᵀ *ᵥ y) := by
  ext i o
  simp only [fixY,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker,
    kroneckerMap_apply,mul_sum,Matrix.mulVec,dotProduct,transpose_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
lemma post (X : Matrix (I × I) O ℝ) (L : Matrix O J ℝ) (y : I → ℝ) :
    fixY (X * L) y = fixY X y * L := by
  ext i j
  simp only [fixY,of_apply,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

variable [DecidableEq I]
  {X : Matrix ((T × I) × (T × I)) O ℝ}
  {A : J → Matrix (T × I) (T × I) ℝ} {B : Matrix (T × I) (T × I) ℝ}
  {L : J → Matrix O (I × I) ℝ}

lemma converts.fix (h : converts X A B L) (y : T × I → ℝ) :
    fixY (goal T I) y = ∑ j, A j * fixY X (Bᵀ *ᵥ y) * L j := by
  unfold converts at h
  rw [← h]
  simp_rw [← evaluate,← post]
  ext i o
  simp only [fixY,of_apply,Matrix.sum_apply,mul_sum]
  rw [sum_comm]

lemma target_eval (y : T × I → ℝ) (t : T) (i p q : I) :
    fixY (goal T I) y (t,i) (p,q) = if i = p then y (t,q) else 0 := by
  simp [fixY,goal,token,Fintype.sum_prod_type,Matrix.one_apply,mul_ite]
  by_cases h : i=p <;> simp [h]

lemma converts.preimage (h : converts X A B L) (u : T × I) :
    ∃ y : T × I → ℝ, y ≠ 0 ∧ Bᵀ *ᵥ y = Pi.single u 1 := by
  have hinj (y : T × I → ℝ) (hy : Bᵀ *ᵥ y = 0) : y = 0 := by
    have hz := h.fix y
    rw [hy,show fixY X 0 = 0 by ext; simp [fixY]] at hz
    simp only [Matrix.mul_zero,Matrix.zero_mul,sum_const_zero] at hz
    ext ⟨t,i⟩
    simpa [target_eval] using congrArg (fun M => M (t,i) (i,i)) hz
  have hu : IsUnit Bᵀ := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y hxy
    exact sub_eq_zero.mp (hinj _ (by rw [mulVec_sub,hxy,sub_self]))
  obtain ⟨y,hy⟩ := mulVec_surjective_iff_isUnit.mpr hu (Pi.single u 1)
  refine ⟨y,?_,hy⟩
  rintro rfl
  simpa using congrFun hy u

omit [Fintype O] in
lemma basis_eval (X : Matrix (I × I) O ℝ) (t : T) (i : I) :
    fixY (token T X) (Pi.single (t,i) 1) =
      Matrix.of fun z o => if z.1 = t then X (z.2,i) o else 0 := by
  ext ⟨u,j⟩ o
  rw [fixY,of_apply,sum_eq_single (t,i)]
  · simp [token]
  · intro k _ hk; simp [hk]
  · simp

lemma target_rank (y : T × I → ℝ) (hy : y ≠ 0) :
    Fintype.card I ≤ (fixY (goal T I) y).rank := by
  obtain ⟨⟨t,q⟩,hq⟩ := Function.ne_iff.mp hy
  change y (t,q) ≠ 0 at hq
  have ht := rank_submatrix_le (fixY (goal T I) y) (fun i => (t,i)) (fun p => (p,q))
  have he : (fixY (goal T I) y).submatrix (fun i => (t,i)) (fun p => (p,q)) =
      y (t,q) • (1 : Matrix I I ℝ) := by
    ext i j; simp [target_eval,Matrix.one_apply]
  rw [he,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hq),rank_one] at ht
  exact ht

end PLGASeparation
