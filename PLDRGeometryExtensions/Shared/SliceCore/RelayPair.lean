module

public import SliceCore.Wide

/-! A centered shift pair can supply an additional row in the next factor
at every width from four onwards. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.RelayPair
open Finset
variable {d : ℕ}

def A (b : Bool) (i : Index d) : Index d → ℤ := shiftPair (Equiv.refl _) b (some i)
def read (x : Index d) (j : Bool) (_ : Unit) (i : Index d) : ℤ :=
  if j ∧ i = x.rev then 1 else 0

def K (b j : Bool) (x y : Index d) : ℤ :=
  let v := if b then d else d+1
  if j then (if x.val+y.val = v then 1 else 0)
  else (if x.val+y.val+1 = v then -1 else 0)

theorem solve (T : Index d → Index d → ℤ) :
    ∃ z : Bool → Slot d true → ℤ, ∀ u y, action (block d true) A z u y = T u y := by
  obtain ⟨z,hz⟩ := solve_pair (c := true) (Equiv.refl (Index d))
    (fun j => if j = 1 then T 0 0 else 0) (fun ⟨i,j⟩ => T i j) (by
      simp [low,up,high,front,Fin.ext_iff])
  exact ⟨z,fun i j => (hz j).2 i⟩

theorem symm (b j : Bool) (x y : Index d) : K b j x y = K b j y x := by
  simp only [K,Nat.add_comm x.val y.val]

theorem corner (hd : 2 ≤ d) (b j : Bool) : K b j (0 : Index d) 0 = 0 := by
  cases b <;> cases j <;> simp [K] <;> omega

theorem index (b : Bool) (x y : Index d) : K b true x.rev y = A b y x := by
  cases b <;> simp [K,A,shiftPair,Fin.ext_iff,Fin.val_rev] <;> split_ifs <;> omega

theorem zero_eval (b : Bool) (u y : Index d) :
    ∑ j, ∑ x, A j u x * K b j x y = 0 := by
  rw [Fintype.sum_bool]
  rw [sum_eq_single u (f := fun x => A false u x * K b false x y)]
  · by_cases h : u.val+1 < d+2
    · rw [sum_eq_single (⟨u.val+1,h⟩ : Index d)]
      · simp [A,shiftPair,h,K]; split_ifs <;> omega
      · intro x _ hx
        simp [A,shiftPair,h,hx]
      · simp
    · have a : ∀ x, A true u x = 0 := fun x => by simp [A,shiftPair,h]
      simp only [a,zero_mul,sum_const_zero,zero_add]
      simp [A,shiftPair,K]; split_ifs <;> omega
  · intro x _ hx
    simp [A,shiftPair,hx]
  · simp

theorem element (hd : 2 ≤ d) (b : Bool) :
    ∃ z : Bool → Slot d true → ℤ, (∀ u y, action (block d true) A z u y = 0) ∧
      ∀ x y, action (block d true) (read x) z () y = A b y x := by
  choose z hz using fun j => encode true (K b j) (symm b j) (fun _ => corner hd b j)
  refine ⟨z,fun u y => ?_,fun x y => ?_⟩
  · simpa only [action,hz] using zero_eval b u y
  · simp [action,read,ite_and,ite_mul,hz,index]

theorem active (hd : 2 ≤ d) {m q : ℕ} (h : Rect (block d true) m q) :
    Active (block d true) (block d true) (Fin (2+m)) (Fin (d+2+q)) := by
  have act := Transfer.active A read A (element hd) solve solve
  exact (act.add h).fin (by simp) (by simp [Index])

theorem two (hd : 2 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    Rect (words (block d true) 2) (2+m) (boost d true (d+2+boost d true m)+1) :=
  carry_close (carry_start (active hd (boosted (by omega) true m hm)))
    (boosted (by omega) true _ (by omega))

theorem five_cube : Realizes 3 true 3 (ceiling 3 true 3) := by
  have a : Rect (words (block 3 true) 2) 6 45 := two (d := 3) (m := 4) (by decide) (by decide)
  have b := boosted (d := 3) (by decide) true 45 (by decide)
  have t : Rect (words (block 3 true) 3) 6 126 :=
    (a.compose b).relabel _ _ (flip_word (block 3 true) 2)
  exact t.realize (by decide)

end IntegralSlices.RelayPair
