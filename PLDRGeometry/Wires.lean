module

public import PLDRGeometry.Gram

@[expose] public section

/-! The s identical token blocks are represented once. Matrix entries in a
block carry, in order, the first input feature a, the first output feature i,
the second output feature j and the second input feature b. The omitted
off-token blocks are zero. Acts on j and b are separate local maps. -/
noncomputable section
open Finset Matrix
namespace PLDR.Wires

abbrev Block (I K : Type) := I → I → Matrix K K ℝ
def bits := Real.logb 2

variable {I K M N : Type}
def wire [DecidableEq I] (P : Matrix K K ℝ) : Block I K :=
  fun a i => if i = a then P else 0

def act [Fintype K] (L : Matrix M K ℝ) (X : Block I K) : Block I M :=
  fun a i => L * X a i * Lᵀ

theorem act_wire [Fintype K] [DecidableEq I] (L : Matrix M K ℝ) (P : Matrix K K ℝ) :
    act L (wire P : Block I K) = wire (L * P * Lᵀ) := by
  funext a i
  by_cases h : i = a <;> simp [act, wire, h]

theorem retract [Fintype K] [Fintype M] [DecidableEq K]
    (J : Matrix M K ℝ) (hj : Jᵀ * J = 1) (X : Block I K) :
    act Jᵀ (act J X) = X := by
  funext a i
  simp only [act, transpose_transpose, Matrix.mul_assoc]
  rw [hj, Matrix.mul_one, ← Matrix.mul_assoc, hj, Matrix.one_mul]

theorem wire_ne [Nonempty I] [Nonempty K] [DecidableEq I] [DecidableEq K] :
    (wire (1 : Matrix K K ℝ) : Block I K) ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty K›
  intro h
  have := congrArg (fun X : Block I K => X a a j j) h
  simp [wire] at this

/-- Imported price laws, restricted to the three-wire format. The first two
wire lengths contribute the fixed scalar base. Values at zero are unused. -/
structure Prices (I : Type) [DecidableEq I] (base len : ℝ) where
  H : ∀ (K : Type) [Fintype K], Block I K → ℝ
  local_map : ∀ {K M : Type} [Fintype K] [Fintype M]
    (L : Matrix M K ℝ) (X : Block I K), act L X ≠ 0 → H M (act L X) ≤ H K X
  product : ∀ (K : Type) [Fintype K] [DecidableEq K] [Nonempty K],
    H K (wire 1) = base + len * bits (Fintype.card K)

variable [Fintype K] [Fintype M] [DecidableEq K]

theorem isometric_price [DecidableEq I] {base len : ℝ} (p : Prices I base len)
    (J : Matrix M K ℝ) (hj : Jᵀ * J = 1) (X : Block I K) (hx : X ≠ 0) :
    p.H M (act J X) = p.H K X := by
  have hr := retract J hj X
  have hn : act J X ≠ 0 := by
    intro he
    rw [he] at hr
    apply hx
    rw [← hr]
    funext a i
    simp [act]
  refine le_antisymm (p.local_map J X hn) ?_
  have hm := p.local_map Jᵀ (act J X) (by rwa [hr])
  rwa [hr] at hm

/-- Proposition 6.1, the price of the projected product, for any factorization P = JJᵀ with orthonormal columns. -/
theorem gram_price [Nonempty I] [Nonempty K] [DecidableEq I]
    (s l12 l13 l23 : ℝ) [Fintype I]
    (p : Prices I (l12 * bits s + l13 * bits (Fintype.card I)) l23)
    (J : Matrix M K ℝ) (hj : Jᵀ * J = 1) :
    p.H M (wire (J * Jᵀ)) =
      l12 * bits s + l13 * bits (Fintype.card I) + l23 * bits (Fintype.card K) := by
  have h := isometric_price p J hj (wire 1) wire_ne
  rw [act_wire, Matrix.mul_one, p.product] at h
  exact h

def dot [Fintype I] (X Y : Block I K) : ℝ :=
  ∑ a, ∑ i, (X a i * (Y a i)ᵀ).trace

section
variable [Fintype I]

omit [DecidableEq K] in
theorem dot_entries (X Y : Block I K) : dot X Y =
    ∑ a, ∑ i, ∑ j, ∑ b, X a i j b * Y a i j b := by
  simp only [dot, trace, diag_apply, Matrix.mul_apply, transpose_apply]

omit [DecidableEq K] in
theorem dot_sym (X Y : Block I K) : dot X Y = dot Y X := by
  simp only [dot_entries, mul_comm]

omit [DecidableEq K] in
theorem dot_sub (X Y Z : Block I K) : dot (X - Y) Z = dot X Z - dot Y Z := by
  simp only [dot_entries,Pi.sub_apply,Matrix.sub_apply,sub_mul,sum_sub_distrib]

omit [DecidableEq K] in
theorem dot_nonneg (X : Block I K) : 0 ≤ dot X X := by
  simp only [dot_entries,← pow_two]
  positivity

omit [DecidableEq K] in
theorem nonzero_of_pair {X Y : Block I K} (h : 0 < dot X Y) : X ≠ 0 := by
  rintro rfl
  simp [dot_entries] at h

omit [DecidableEq K] in
theorem adjoint_act (J : Matrix M K ℝ) (X : Block I M) (Y : Block I K) :
    dot (act Jᵀ X) Y = dot X (act J Y) := by
  unfold dot act
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  simp only [transpose_transpose, transpose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Jᵀ]
  simp only [Matrix.mul_assoc]

theorem projection_contracts (J : Matrix M K ℝ) (hj : Jᵀ * J = 1) (X : Block I M) :
    dot (act Jᵀ X) (act Jᵀ X) ≤ dot X X := by
  let Y := act J (act Jᵀ X)
  have hp : dot X Y = dot (act Jᵀ X) (act Jᵀ X) := (adjoint_act J X _).symm
  have hq : dot Y Y = dot (act Jᵀ X) (act Jᵀ X) := by
    change dot Y (act J _) = _
    rw [← adjoint_act]
    unfold Y
    rw [retract J hj]
  have h := dot_nonneg (X-Y)
  rw [dot_sub, dot_sym X (X-Y), dot_sym Y (X-Y), dot_sub, dot_sub,
    dot_sym Y X, hp, hq] at h
  linarith

end
end PLDR.Wires
