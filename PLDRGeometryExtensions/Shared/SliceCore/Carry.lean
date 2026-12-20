module

public import SliceCore.Capacity

/-! Carry a spare row into a neighboring tensor factor. A transfer preserves
all intermediate outputs while independently producing an additional row. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Finset
variable {I O J Q K P U H : Type}
  [Fintype I] [Fintype O] [Fintype J] [Fintype Q] [Fintype K] [Fintype P]

def mix (A : J → Q → I → ℤ) (B : Q → U → K → ℤ) (j : J) (u : U) (x : I × K) :=
  ∑ t, A j t x.1 * B t u x.2

theorem relay (V : Slice O I) (W : Slice P K) (A : J → Q → I → ℤ) (B : Q → U → K → ℤ)
    (z : P → J → O → ℤ) (b : I → Q → P → ℤ)
    (hz : ∀ p t y, action V A (z p) t y = b y t p) (u : U) (y : I) (y' : K) :
    action (joined V W) (mix A B) (fun j o => z o.2 j o.1) u (y,y') =
      action W B (b y) u y' := by
  have formula (j : J) (x : I) (a : K) :
      mix A B j u (x,a) * (∑ o, joined V W o (x,a) (y,y') * z o.2 j o.1) =
      ∑ t, ∑ p, B t u a * (W p a y' * (A j t x * ∑ o, V o x y * z p j o)) := by
    unfold mix
    rw [sum_mul]
    simp only [joined, Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  conv_lhs =>
    rw [action]
    arg 2; ext j
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    arg 2; ext a
    rw [formula]
  simp only [action, ← hz, mul_sum]
  -- Put both sides in the same summation order.
  conv_lhs =>
    arg 2; ext j
    arg 2; ext x
    rw [sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]

def bonus (V : Slice O I) (W : Slice P K) (D : K → J → Unit → I → ℤ)
    (z : P → J → O → ℤ) (y : I) (v : K) : ℤ :=
  ∑ x, ∑ b, action V (D x) (z b) () y * W b x v

theorem bonus_join (V : Slice O I) (W : Slice P K) (D : K → J → Unit → I → ℤ)
    (z : P → J → O → ℤ) (y : I) (v : K) :
    action (joined V W) (fun j u a => D a.2 j u a.1) (fun j o => z o.2 j o.1) () (y,v) =
      bonus V W D z y v := by
  simp only [action,joined,Fintype.sum_prod_type,bonus,mul_sum,sum_mul]
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def Active (V : Slice O I) (W : Slice P K) (J Q : Type) [Fintype J] : Prop :=
  ∃ (A : J → Q → I → ℤ) (D : K → J → Unit → I → ℤ),
    ∀ (T : P → Q → I → ℤ) (f : I → K → ℤ), ∃ z : P → J → O → ℤ,
      (∀ p u y, action V A (z p) u y = T p u y) ∧ (∀ y v, bonus V W D z y v = f y v)

variable {V : Slice O I} {W : Slice P K}

theorem Active.close (h : Active V W J Q) (k : Covers W Q U) :
    Covers (joined V W) J (Option U) := by
  obtain ⟨A,D,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  let L (j : J) : Option U → I × K → ℤ
    | some u => mix A B j u
    | none => fun a => D a.2 j () a.1
  refine ⟨L,fun T => ?_⟩
  choose b hb using fun y : I => hB (fun u y' => T (some u) (y,y'))
  obtain ⟨z,hz,hf⟩ := hA (fun p u y => b y u p) (fun y v => T none (y,v))
  refine ⟨fun j o => z o.2 j o.1,?_⟩
  rintro (_|u) ⟨y,v⟩
  · exact (bonus_join V W D z y v).trans (hf y v)
  · exact (relay V W A B z b hz u y v).trans (hb y u v)

theorem Active.next {O' : Type} [Fintype H] [Fintype O'] {X : Slice O' H}
    (h : Active V W J Q) (k : Active W X Q U) :
    Active (joined V W) X J (Option U) := by
  obtain ⟨A,D,hA⟩ := h
  obtain ⟨B,E,hB⟩ := k
  let L (j : J) : Option U → I × K → ℤ
    | some u => mix A B j u
    | none => fun a => D a.2 j () a.1
  refine ⟨L,fun x => mix A (E x), fun T f => ?_⟩
  choose b hb ht using fun y : I =>
    hB (fun p u v => T p (some u) (y,v)) (fun v x => f (y,v) x)
  choose z hz hf using fun p : O' =>
    hA (fun a u y => b y p u a) (fun y v => T p none (y,v))
  refine ⟨fun p j o => z p o.2 j o.1,?_,?_⟩
  · rintro p (_|u) ⟨y,v⟩
    · exact (bonus_join V W D (z p) y v).trans (hf p y v)
    · exact (relay V W A B (z p) (fun y => b y p) (hz p) u y v).trans (hb y p u v)
  · rintro ⟨y,v⟩ x
    rw [← ht y v x]
    unfold bonus
    exact sum_congr rfl fun a _ => sum_congr rfl fun p _ =>
      congrArg (· * X p a x) (relay V W A (E a) (z p) (fun y => b y p) (hz p) () y v)

end IntegralSlices
