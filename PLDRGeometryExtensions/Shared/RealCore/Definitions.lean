module

public import RealCore.Matrix

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

noncomputable section
open Matrix
namespace PLDR.Wires
abbrev Block (I K : Type) := I → I → Matrix K K ℝ
variable {I K : Type}
def wire [DecidableEq I] (P : Matrix K K ℝ) : Block I K :=
  fun a i => if i = a then P else 0
variable [DecidableEq I]
def swapped (P : Matrix I I ℝ) : Block I I :=
  fun a i => Matrix.of fun j b => if i = b then P j a else 0
def mid (X Y : Block I I) := fun a i =>
  Matrix.of fun j b => (X a i j b + Y a i j b) / 2

abbrev full (I : Type) [DecidableEq I] : Block I I := wire (1 : Mat I)
abbrev polar (P : Mat I) := mid (wire P) (swapped P)
def bits := Real.logb 2

theorem wire_apply (P : Mat I) (a i j b : I) :
    wire P a i j b = if i = a then P j b else 0 := by
  by_cases h : i = a <;> simp [wire,h]

end PLDR.Wires
end
/-! An explicit orthonormal frame for the centering projector. Option K
labels a distinguished coordinate together with the |K| others. -/
noncomputable section
open Finset Matrix
namespace PLDR.Wires
variable {K : Type} [Fintype K] [DecidableEq K]

def rootDim (K : Type) [Fintype K] : ℝ := Real.sqrt (Fintype.card K + 1 : ℝ)
def shift (K : Type) [Fintype K] := 1 / (rootDim K * (rootDim K + 1))

def frame (K : Type) [Fintype K] [DecidableEq K] : Matrix (Option K) K ℝ :=
  Matrix.of fun i j => match i with
    | none => -(1 / rootDim K)
    | some a => (if a = j then 1 else 0) - shift K

def centering (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 1 / (Fintype.card I : ℝ)

omit [DecidableEq K] in
theorem constants (K : Type) [Fintype K] :
    let r := rootDim K
    let c := shift K
    let n : ℝ := Fintype.card K
    (1/r)^2 = 1/(n+1) ∧
    n*c^2 - 2*c = -1/(n+1) ∧
    -(1/r)*(1-n*c) = -1/(n+1) := by
  have h : 0 < rootDim K := by unfold rootDim; positivity
  have e : (Fintype.card K : ℝ) = rootDim K ^ 2 - 1 := by
    unfold rootDim; rw [Real.sq_sqrt (by positivity)]; ring
  dsimp only [shift]
  rw [e]
  simp only [sub_add_cancel]
  constructor
  · ring
  constructor <;> field_simp <;> ring

theorem frame_dot (i j : K) :
    (∑ a, ((if a = i then (1:ℝ) else 0) - shift K) *
      ((if a = j then (1:ℝ) else 0) - shift K)) =
      (if i = j then 1 else 0) + ((Fintype.card K : ℝ)*shift K ^ 2 - 2*shift K) := by
  simp [sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite]
  simp only [eq_comm (a := j) (b := i)]
  ring

theorem frame_orthogonal (K : Type) [Fintype K] [DecidableEq K] :
    (frame K)ᵀ * frame K = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [transpose_apply,frame, Matrix.of_apply,Matrix.one_apply]
  rw [frame_dot, (constants K).2.1]
  rw [neg_mul_neg, ← pow_two, (constants K).1, neg_div]
  ring

theorem frame_projection (K : Type) [Fintype K] [DecidableEq K] :
    frame K * (frame K)ᵀ = centering (Option K) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [centering, Matrix.of_apply, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    transpose_apply]
  obtain ⟨h₁,h₂,h₃⟩ := constants K
  cases i <;> cases j
  · simp [frame]
    have he : ((Fintype.card K : ℝ) + 1) * (1/(Fintype.card K + 1 : ℝ)) = 1 := by
      field_simp
    linear_combination (Fintype.card K : ℝ) * h₁ + he
  · simp only [frame,Matrix.of_apply, ← mul_sum,sum_sub_distrib, sum_const,card_univ,
      nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true, reduceCtorEq, ite_false, zero_sub]
    simpa only [neg_div] using h₃
  · simp only [frame,Matrix.of_apply, ← sum_mul,sum_sub_distrib, sum_const,card_univ,
      nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true, reduceCtorEq, ite_false, zero_sub]
    rw [mul_comm]
    simpa only [neg_div] using h₃
  · rename_i a b
    simp only [frame,Matrix.of_apply,Option.some.injEq]
    simp_rw [eq_comm (a := a), eq_comm (a := b)]
    rw [frame_dot,h₂]
    simp [neg_div,sub_eq_add_neg]

end PLDR.Wires
