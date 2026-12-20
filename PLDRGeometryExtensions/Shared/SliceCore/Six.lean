module

public import SliceCore.Even
public import SliceCore.Transfer

/-! Two explicit kernel elements of the even triple at width six.
Reading label one in reverse order recovers the pair of shifted maps. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Six
open Finset IntegralSlices.Path
abbrev I := Index 4
abbrev V := block 4 false
abbrev O := Slot 4 false
abbrev Q := Outputs 2

def letter : Letters 2 ≃ I where
  toFun
    | none => 5
    | some (.inl i) => ⟨i.val,by omega⟩
    | some (.inr a) => ⟨a.val+3,by omega⟩
  invFun := ![some (.inl 0),some (.inl 1),some (.inl 2),some (.inr 0),some (.inr 1),none]
  left_inv := by
    rintro (_|i|a)
    · rfl
    · fin_cases i <;> rfl
    · fin_cases a <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

abbrev A := terminal letter
def pair (b : Bool) (u : I) : I → ℤ := shiftPair (Equiv.refl _) b (some u)
def read (x : I) (j : Fin 3) (_ : Unit) (i : I) : ℤ :=
  if j = 1 ∧ i = x then -1 else 0

def elem (i j : ℕ) (x y : I) : ℤ :=
  if (x.val = i ∧ y.val = j) ∨ (x.val = j ∧ y.val = i) then 1 else 0

def K (b : Bool) (j : Fin 3) (x y : I) : ℤ :=
  match b,j with
  | false,0 => -elem 0 0 x y + elem 3 5 x y + elem 4 4 x y - elem 4 5 x y + elem 5 5 x y
  | false,1 => -elem 0 5 x y - elem 1 4 x y - elem 2 3 x y
  | false,2 => elem 0 2 x y + elem 1 1 x y
  | true,0 => -elem 0 1 x y + elem 4 5 x y - elem 5 5 x y
  | true,1 => -elem 1 5 x y - elem 2 4 x y - elem 3 3 x y
  | true,2 => elem 0 3 x y + elem 1 2 x y

theorem symmetric : ∀ b j x y, K b j x y = K b j y x := by decide +kernel

theorem index : ∀ (b : Bool) (x y : I),
    -K b 1 x y = pair b y.rev x := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem zero_eval : ∀ (b : Bool) (u : Q) (y : I),
    ∑ j, ∑ x, A j u x * K b j x y = 0 := by
  decide +kernel

theorem element (b : Bool) :
    ∃ z : Fin 3 → O → ℤ, (∀ u y, action V A z u y = 0) ∧
      ∀ x y, action V (read x) z () y = pair b y.rev x := by
  choose z hz using fun j => encode false (K b j) (symmetric b j) (by simp)
  refine ⟨z,fun u y => ?_,fun x y => ?_⟩
  · simpa only [V,action,hz] using zero_eval b u y
  · simp [action,V,read,ite_and,ite_mul,hz,index]

theorem solve_pair_reverse (f : I → I → ℤ) :
    ∃ r : Bool → O → ℤ, ∀ y v, action V pair r y.rev v = f y v := by
  obtain ⟨r,h⟩ := solve_pair (c := false) (Equiv.refl I) 0 (fun ⟨u,v⟩ => f u.rev v) (by simp)
  refine ⟨r,fun y v => ?_⟩
  simpa [action,pair,V] using (h v).2 y.rev

theorem active : Active V V (Fin 3) (Fin 10) := by
  suffices Active V V (Fin 3) Q from this.fin (by simp) (by simp [Q,Outputs,Vertex])
  apply Transfer.active A read (fun b y => pair b y.rev) element _ (terminal_solve letter)
  intro f
  obtain ⟨r,hr⟩ := solve_pair_reverse f
  exact ⟨r,fun y v => by simpa only [action] using hr y v⟩

theorem square : Realizes 4 false 2 3 := by
  have a : Rect V 10 35 := (pair_ordinary 4).scale 5
  have t : Rect (words V 2) 3 36 := carry_close (carry_start active) a
  exact t.realize (by decide)

end IntegralSlices.Six
