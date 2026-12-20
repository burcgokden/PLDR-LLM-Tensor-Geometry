module

public import SliceCore.Active

/-! A second rectangular map appears on two kernel elements of the first. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Transfer
open Finset

variable {I O J Q : Type} [Fintype I] [Fintype O] [Fintype J]
    {V : Slice O I} (A : J → Q → I → ℤ)
    (read : I → J → Unit → I → ℤ) (P : Bool → I → I → ℤ)
    (element : ∀ b : Bool, ∃ z : J → O → ℤ, (∀ u y, action V A z u y = 0) ∧
      ∀ x y, action V (read x) z () y = P b y x)
    (hp : ∀ f : I → I → ℤ, ∃ r : Bool → O → ℤ, ∀ y v, action V P r y v = f y v)
    (hA : ∀ T : Q → I → ℤ, ∃ z : J → O → ℤ, ∀ u y, action V A z u y = T u y)

include element hp in
theorem kernel (f : I → I → ℤ) :
    ∃ z : O → J → O → ℤ, (∀ p u y, action V A (z p) u y = 0) ∧
      ∀ y v, bonus V V read z y v = f y v := by
  obtain ⟨r,hr⟩ := hp f
  choose a ha hb using element
  let z (p : O) (j : J) (o : O) := ∑ b, a b j o * r b p
  have lin {U : Type} (L : J → U → I → ℤ) (p : O) (u : U) (y : I) :
      action V L (z p) u y = ∑ b, action V L (a b) u y * r b p := by
    simp only [action,z,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm (f := fun b j => ∑ x, ∑ o, L j u x * (V o x y * a b j o) * r b p)]
    apply sum_congr rfl
    intro j _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨z,fun p u y => by simp only [lin,ha,zero_mul,sum_const_zero],fun y v => ?_⟩
  rw [← hr]
  simp only [bonus,lin,hb]
  simp only [action,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (f := fun b x => ∑ p, P b y x * (V p x v * r b p))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include element hp hA in
theorem active : Active V V J Q := by
  refine ⟨A,read,fun T f => ?_⟩
  choose z hz using fun p => hA (T p)
  obtain ⟨k,hk,hb⟩ := kernel A read P element hp (fun y v => f y v - bonus V V read z y v)
  have linear {U : Type} (L : J → U → I → ℤ) (p : O) (u : U) (y : I) :
      action V L (z p+k p) u y = action V L (z p) u y + action V L (k p) u y := by
    simp only [action,Pi.add_apply,mul_add,sum_add_distrib]
  refine ⟨fun p => z p + k p,fun p u y => by rw [linear,hk,add_zero]; exact hz p u y,fun y v => ?_⟩
  have e : bonus V V read (fun p => z p + k p) y v =
      bonus V V read z y v + bonus V V read k y v := by
    simp only [bonus,linear,add_mul,sum_add_distrib]
  rw [e,hb,add_sub_cancel]

end IntegralSlices.Transfer
