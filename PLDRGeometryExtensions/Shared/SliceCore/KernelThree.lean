module

public import SliceCore.Active
public import SliceCore.Growth

/-! Two independent pairs of labels in width three supply an extra row at
the next tensor factor. Their kernel generators have invertible second slices. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Three
open Finset
abbrev I := Index 1
abbrev O := Slot 1 true
abbrev V := block 1 true
abbrev J := Fin 2 × Bool
abbrev Q := Fin 2 × I

def pair (b : Bool) (u : I) : I → ℤ := shiftPair (Equiv.refl _) b (some u)

def twoPairs (j : J) (u : Q) (x : I) : ℤ :=
  if j.1 = u.1 then pair j.2 u.2 x else 0

theorem solve (T : Q → I → ℤ) :
    ∃ z : J → O → ℤ, ∀ u y, action V twoPairs z u y = T u y := by
  have h (a : Fin 2) := solve_pair (c := true) (Equiv.refl I)
    (fun j => if j = 1 then T (a,0) 0 else 0)
    (fun ⟨i,j⟩ => T (a,i) j) (by simp [low,up,high,front,Fin.ext_iff])
  choose z hz using h
  refine ⟨fun j => z j.1 j.2,?_⟩
  rintro ⟨a,i⟩ y
  simpa [action,twoPairs,pair,Fintype.sum_prod_type,ite_mul,V] using (hz a y).2 i

def read (P : Fin 2 → I → I → ℤ) (x : I) (j : J) (_ : Unit) (i : I) : ℤ :=
  if j.2 then P j.1 i.rev x else 0

theorem spare_pair (P : Fin 2 → I → I → ℤ) (t : Fin 2 → ℤ) :
    ∃ z : J → O → ℤ, (∀ u y, action V twoPairs z u y = 0) ∧
      ∀ x y, action V (read P x) z () y = ∑ a, P a y x * t a := by
  let M (a : Fin 2) (b : Bool) (i j : I) : ℤ :=
    if b then (if i.val+j.val = 2 then t a else 0)
    else (if i.val+j.val = 1 then -(t a) else 0)
  have hm (a b) (i j : I) : M a b i j = M a b j i := by simp only [M,Nat.add_comm i.val]
  choose z hz using fun a b => encode true (M a b) (hm a b) (by simp [M])
  refine ⟨fun j => z j.1 j.2,?_,?_⟩
  · rintro ⟨a,i⟩ y
    simp [action,twoPairs,pair,V,Fintype.sum_prod_type,ite_mul,hz,shiftPair]
    fin_cases i <;> fin_cases y <;> simp [M,I,Index,Fin.sum_univ_succ]
  · intro x y
    simp only [action,V,Fintype.sum_prod_type,Fintype.sum_bool,read,ite_true,
      Bool.false_eq_true,ite_false,hz,zero_mul,sum_const_zero,add_zero]
    apply sum_congr rfl
    intro a _
    have e (i : I) : i.val + y.val = 2 ↔ i = y.rev := by
      simp only [Fin.ext_iff,Fin.val_rev,I,Index]
      omega
    simp [M,e,mul_ite]

theorem kernel (P : Fin 2 → I → I → ℤ)
    (hP : ∀ T : I → I → ℤ, ∃ r : Fin 2 → O → ℤ, ∀ u y, action V P r u y = T u y)
    (f : I → I → ℤ) :
    ∃ z : O → J → O → ℤ, (∀ p u y, action V twoPairs (z p) u y = 0) ∧
      ∀ y v, bonus V V (read P) z y v = f y v := by
  obtain ⟨r,hr⟩ := hP f
  choose z hz hu using fun p => spare_pair P (fun a => r a p)
  refine ⟨z,hz,fun y v => ?_⟩
  rw [← hr]
  simp only [bonus,hu]
  simp only [action,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (f := fun a x => ∑ p, P a y x * (V p x v * r a p))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem linear {U : Type} (A : J → U → I → ℤ) (z w : J → O → ℤ) (u : U) (y : I) :
    action V A (z+w) u y = action V A z u y + action V A w u y := by
  simp only [action,Pi.add_apply,mul_add,sum_add_distrib]

theorem active_four : Active V V (Fin 4) (Fin 6) := by
  have hv : Covers V (Fin 2) I := Covers.rows (pair_base 1 true) (Function.Embedding.refl _)
  obtain ⟨P,hP⟩ := hv
  suffices Active V V J Q from this.fin (by simp [J]) (by simp [Q,I,Index])
  refine ⟨twoPairs,read P,fun T f => ?_⟩
  choose z hz using fun p => solve (T p)
  obtain ⟨k,hk,hb⟩ := kernel P hP (fun y v => f y v - bonus V V (read P) z y v)
  refine ⟨fun p => z p + k p,fun p u y => by rw [linear,hz,hk,add_zero],fun y v => ?_⟩
  have a : bonus V V (read P) (fun p => z p + k p) y v =
      bonus V V (read P) z y v + bonus V V (read P) k y v := by
    simp only [bonus,linear,add_mul,sum_add_distrib]
  rw [a,hb,add_sub_cancel]

theorem active_group (a : ℕ) : Active V V (Fin (4+a*3)) (Fin (6+a*5)) := by
  have h : Rect V 3 5 := centered_full (d := 1) le_rfl
  exact (active_four.add (h.scale a)).fin (by simp) (by simp)

end IntegralSlices.Three
