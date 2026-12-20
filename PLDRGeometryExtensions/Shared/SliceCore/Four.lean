module

public import SliceCore.Transfer
public import SliceCore.Growth

/-! At width four the two anti-diagonals left free by the centered pair
supply another shift pair at the next stage. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Four
open Finset
abbrev I := Index 2
abbrev O := Slot 2 true
abbrev V := block 2 true

def A (b : Bool) (i : I) : I → ℤ := shiftPair (Equiv.refl _) b (some i)
def read (x : I) (j : Bool) (_ : Unit) (i : I) : ℤ :=
  if j ∧ i = x.rev then 1 else 0

def K (b j : Bool) (x y : I) : ℤ :=
  let v := if b then 2 else 3
  if j then (if x.val+y.val = v then 1 else 0)
  else (if x.val+y.val+1 = v then -1 else 0)

theorem solve (T : I → I → ℤ) :
    ∃ z : Bool → O → ℤ, ∀ u y, action V A z u y = T u y := by
  obtain ⟨z,hz⟩ := solve_pair (c := true) (Equiv.refl I)
    (fun j => if j = 1 then T 0 0 else 0) (fun ⟨i,j⟩ => T i j) (by
      simp [low,up,high,front,Fin.ext_iff])
  exact ⟨z,fun i j => (hz j).2 i⟩

theorem symm : ∀ b j x y, K b j x y = K b j y x := by decide +kernel
theorem corner : ∀ b j, K b j 0 0 = 0 := by decide +kernel
theorem index : ∀ (b : Bool) (x y : I), K b true x.rev y = A b y x := by decide +kernel
theorem zero_eval : ∀ (b : Bool) (u y : I), ∑ j, ∑ x, A j u x * K b j x y = 0 := by
  decide +kernel

theorem element (b : Bool) :
    ∃ z : Bool → O → ℤ, (∀ u y, action V A z u y = 0) ∧
      ∀ x y, action V (read x) z () y = A b y x := by
  choose z hz using fun j => encode true (K b j) (symm b j) (fun _ => corner b j)
  refine ⟨z,fun u y => ?_,fun x y => ?_⟩
  · simpa only [V,action,hz] using zero_eval b u y
  · simp [action,V,read,ite_and,ite_mul,hz,index]

theorem active_group (a : ℕ) : Active V V (Fin (2+a*4)) (Fin (4+a*9)) := by
  have act := Transfer.active A read A element solve solve
  have h : Rect V 4 9 := centered_full (d := 2) (by decide)
  exact (act.add (h.scale a)).fin (by simp) (by simp [I,Index])

theorem plain (q : ℕ) (h : 2 ≤ q) : Rect V q (grow 2 true q) := grows 2 true (by decide) q h

theorem more {m n q : ℕ} (p : Rect (words V n) m q) (h : 2 ≤ q) :
    Rect (words V (n+1)) m (grow 2 true q) :=
  (p.compose (plain q h)).relabel _ _ (flip_word V n)

theorem three : Realizes 2 true 3 6 := by
  have a : Rect (words V 2) 6 29 := carry_close (carry_start (active_group 1)) (plain 13 (by decide))
  exact (more a (by decide)).realize (by decide)

theorem five : Realizes 2 true 5 18 := by
  have a : Rect (words V 2) 18 91 := carry_close (carry_start (active_group 4)) (plain 40 (by decide))
  have b : Rect (words V 3) 18 204 := more a (by decide)
  have c : Rect (words V 4) 18 459 := more b (by decide)
  exact (more c (by decide)).realize (by decide)

end IntegralSlices.Four
