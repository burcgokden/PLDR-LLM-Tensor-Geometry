module

public import Mathlib

/-! Integer symmetric slices and their two translates. The zero corner
condition is imposed on both summands even for the ordinary polarization. -/
@[expose] public section
noncomputable section
open Matrix
namespace IntegralSlices

abbrev Index (d : ℕ) := Fin (d+2)
abbrev Cell (d : ℕ) := Index d × Index d
abbrev Slot (d : ℕ) (c : Bool) :=
  {p : Sym2 (Index d) // ¬(c = true ∧ p = s(0,0))}

variable {d : ℕ}

theorem slots (d : ℕ) (c : Bool) :
    Fintype.card (Slot d c) = (d+2)*(d+3)/2 - (if c then 1 else 0) := by
  unfold Slot
  rw [Fintype.card_subtype_compl, Sym2.card, Nat.choose_two_right]
  cases c <;> simp [Index, Nat.mul_comm]

/-- A coefficient in a column of the identity and shifted slice family. -/
def table (d : ℕ) (c : Bool) : Matrix (Cell d) (Bool × Slot d c) ℤ :=
  Matrix.of fun (i,j) (b,k) =>
    if b then
      if h : i.val+1 < d+2 then
        (if s((⟨i.val+1,h⟩ : Index d), j) = k.val then 1 else 0)
      else 0
    else if s(i,j) = k.val then 1 else 0

def up (B : Index d → Index d → ℤ) (i j : Index d) : ℤ :=
  if h : i.val+1 < d+2 then B ⟨i.val+1,h⟩ j else 0

def extend (T : Cell d → ℤ) (i j : ℕ) : ℤ :=
  if h : i < d+2 ∧ j < d+2 then T (⟨i,h.1⟩,⟨j,h.2⟩) else 0

def upper (T : Cell d → ℤ) : ℕ → ℕ → ℤ
  | 0, j => if j = 1 then T (0,0) else 0
  | i+1, j => if j < d+2 then extend T i j - extend T j i + upper T i (j+1) else 0

def reflectUpper (T : Cell d → ℤ) (i j : Index d) : ℤ :=
  upper T (min i.val j.val) (max i.val j.val)

theorem decompose (T : Cell d → ℤ) :
    ∃ A B : Index d → Index d → ℤ, (∀ i j, A i j = A j i) ∧
      (∀ i j, B i j = B j i) ∧ A 0 0 = 0 ∧ B 0 0 = 0 ∧
      ∀ i j, T (i,j) = A i j + up B i j := by
  let B := reflectUpper T
  let A (i j : Index d) := T (i,j) - up B i j
  have outside (i : ℕ) : upper T i (d+2) = 0 := by
    cases i <;> simp [upper]
  have step (i j : Index d) (h : i.val < j.val) : A i j = A j i := by
    have f : up B i j = T (i,j) - T (j,i) + upper T i.val (j.val+1) := by
      have hi : i.val+1 < d+2 := by omega
      simp only [up, dite_eq_left hi, B, reflectUpper, min_eq_left (show i.val+1 ≤ j.val from h), max_eq_right (show i.val+1 ≤ j.val from h), upper,
        ite_eq_left j.isLt, extend, dite_eq_left (And.intro i.isLt j.isLt),
        dite_eq_left (And.intro j.isLt i.isLt)]
    have g : up B j i = upper T i.val (j.val+1) := by
      unfold up
      split
      · have e : i.val ≤ j.val+1 := by omega
        simp only [B, reflectUpper, min_eq_right e, max_eq_left e]
      · rw [show j.val+1 = d+2 by omega, outside]
    unfold A
    rw [f, g]
    ring
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · intro i j
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact step _ _ h
    · rw [Fin.ext h]
    · exact (step _ _ h).symm
  · intro i j
    simp only [B, reflectUpper, min_comm i.val, max_comm i.val]
  · simp [A, B, up, reflectUpper, upper]
  · simp [B, reflectUpper, upper]
  · intro i j
    exact (sub_add_cancel _ _).symm

theorem basis_eval {c : Bool} (A : Index d → Index d → ℤ)
    (h : ∀ i j, A i j = A j i) (hz : A 0 0 = 0) (i j : Index d) :
    (∑ k : Slot d c, (if s(i,j) = k.val then (1:ℤ) else 0) *
      Sym2.lift ⟨A,h⟩ k.val) = A i j := by
  by_cases hp : ¬(c = true ∧ s(i,j) = s(0,0))
  · let b : Slot d c := ⟨s(i,j),hp⟩
    rw [Finset.sum_eq_single b]
    · simp [b]
    · intro k _ hk
      rw [ite_eq_right (fun e => hk (Subtype.ext e.symm)), zero_mul]
    · simp
  · push Not at hp
    have he := congrArg (Sym2.lift ⟨A,h⟩) hp.2
    change A i j = A 0 0 at he
    rw [he, hz]
    exact Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (fun e => k.property ⟨hp.1,e.symm.trans hp.2⟩), zero_mul]

theorem two (d : ℕ) (c : Bool) :
    Function.Surjective (table d c).mulVec := by
  intro T
  obtain ⟨A,B,ha,hb,za,zb,ht⟩ := decompose T
  refine ⟨fun (b,k) => if b then Sym2.lift ⟨B,hb⟩ k.val else Sym2.lift ⟨A,ha⟩ k.val, ?_⟩
  funext ⟨i,j⟩
  rw [ht, add_comm (A i j)]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, table,
    of_apply, ite_true, Bool.false_eq_true, ite_false]
  rw [basis_eval A ha za]
  unfold up
  split
  · simp only [basis_eval B hb zb]
  · simp

end IntegralSlices
