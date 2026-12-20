module

public import SliceCore.Active

/-! Use several kernel elements to supply independent rows in the next factor. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Several
open Finset

variable {I O J Q U B : Type} [Fintype B] [Fintype Q] [Fintype I] [Fintype O] [Fintype J]
    {V : Slice O I} (A : J → Q → I → ℤ)
    (read : U → I → J → Unit → I → ℤ) (P : B → U × I → I → ℤ)
    (element : ∀ b : B, ∃ z : J → O → ℤ, (∀ u y, action V A z u y = 0) ∧
      ∀ u x y, action V (read u x) z () y = P b (u,y) x)
    (hp : ∀ f : U × I → I → ℤ, ∃ r : B → O → ℤ, ∀ y v, action V P r y v = f y v)
    (hA : ∀ T : Q → I → ℤ, ∃ z : J → O → ℤ, ∀ u y, action V A z u y = T u y)

omit [Fintype Q] in
include element hp in
theorem kernel (f : U × I → I → ℤ) :
    ∃ z : O → J → O → ℤ, (∀ p u y, action V A (z p) u y = 0) ∧
      ∀ u y v, bonus V V (read u) z y v = f (u,y) v := by
  obtain ⟨r,hr⟩ := hp f
  choose a ha hb using element
  let z (p : O) (j : J) (o : O) := ∑ b, a b j o * r b p
  have lin {F : Type} (L : J → F → I → ℤ) (p : O) (u : F) (y : I) :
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
  refine ⟨z,fun p u y => by simp only [lin,ha,zero_mul,sum_const_zero],fun u y v => ?_⟩
  rw [← hr]
  simp only [bonus,lin,hb]
  simp only [action,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (f := fun b x => ∑ p, P b (u,y) x * (V p x v * r b p))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include element hp hA in
theorem close {F : Type} (hQ : Covers V Q F) : Covers (joined V V) J (F ⊕ U) := by
  obtain ⟨E,hE⟩ := hQ
  let L (j : J) : F ⊕ U → I × I → ℤ :=
    Sum.elim (mix A E j) (fun u a => read u a.2 j () a.1)
  refine ⟨L,fun T => ?_⟩
  choose b hb using fun y : I => hE (fun u w => T (.inl u) (y,w))
  choose z hz using fun p : O => hA (fun u y => b y u p)
  obtain ⟨k,hk,hb'⟩ := kernel A read P element hp
    (fun ⟨u,y⟩ v => T (.inr u) (y,v) - bonus V V (read u) z y v)
  have linear {F : Type} (L : J → F → I → ℤ) (p : O) (u : F) (y : I) :
      action V L (z p+k p) u y = action V L (z p) u y + action V L (k p) u y := by
    simp only [action,Pi.add_apply,mul_add,sum_add_distrib]
  let r (p : O) := z p + k p
  refine ⟨fun j o => r o.2 j o.1,?_⟩
  rintro (u|u) ⟨y,v⟩
  · have hr (p : O) (q : Q) (i : I) : action V A (r p) q i = b i q p := by
      rw [show r p = z p + k p from rfl,linear,hk,add_zero,hz]
    exact (relay V V A E r b hr u y v).trans (hb y u v)
  · have e : bonus V V (read u) r y v = bonus V V (read u) z y v + bonus V V (read u) k y v := by
      simp only [bonus,r,linear,add_mul,sum_add_distrib]
    exact (bonus_join V V (read u) r y v).trans (by rw [e,hb',add_sub_cancel])

end IntegralSlices.Several
