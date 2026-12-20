module

public import SliceCore.Maps

/-! A pair of shifted embeddings solves a rectangular system with one extra row.
For the centered form, two equations on that extra row suffice. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace IntegralSlices

variable {d : ℕ} {c : Bool}

/-- Use the row before the first ordinary row to prescribe the boundary. -/
def front (v : Index d → ℤ) (T : Cell d → ℤ) : ℕ → ℕ → ℤ
  | 0, j => if h : j < d+2 then v ⟨j,h⟩ else 0
  | i+1, j => if j < d+2 then extend T i j - extend T j i + front v T i (j+1) else 0

def high (v : Index d → ℤ) (T : Cell d → ℤ) (i j : Index d) : ℤ :=
  front v T (min i.val j.val) (max i.val j.val)

def low (v : Index d → ℤ) (T : Cell d → ℤ) (i j : Index d) : ℤ :=
  T (i,j) - up (high v T) i j

theorem high_row (v : Index d → ℤ) (T : Cell d → ℤ) (j : Index d) :
    high v T 0 j = v j := by simp [high, front]

theorem high_symm (v : Index d → ℤ) (T : Cell d → ℤ) (i j : Index d) :
    high v T i j = high v T j i := by simp only [high, min_comm i.val, max_comm i.val]

theorem low_symm (v : Index d → ℤ) (T : Cell d → ℤ) (i j : Index d) :
    low v T i j = low v T j i := by
  have outside (i : ℕ) : front v T i (d+2) = 0 := by cases i <;> simp [front]
  have step (i j : Index d) (h : i.val < j.val) : low v T i j = low v T j i := by
    have f : up (high v T) i j = T (i,j) - T (j,i) + front v T i.val (j.val+1) := by
      have hi : i.val+1 < d+2 := by omega
      have e : i.val+1 ≤ j.val := h
      simp only [up, dite_eq_left hi, high, min_eq_left e, max_eq_right e, front,
        ite_eq_left j.isLt, extend, dite_eq_left (And.intro i.isLt j.isLt),
        dite_eq_left (And.intro j.isLt i.isLt)]
    have g : up (high v T) j i = front v T i.val (j.val+1) := by
      unfold up
      split
      · have e : i.val ≤ j.val+1 := by omega
        simp only [high, min_eq_right e, max_eq_left e]
      · rw [show j.val+1 = d+2 by omega, outside]
    unfold low
    rw [f, g]
    ring
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact step _ _ h
  · rw [Fin.ext h]
  · exact (step _ _ h).symm

/-- Coordinates of an allowed symmetric integer matrix in the unordered basis. -/
theorem encode (c : Bool) (M : Index d → Index d → ℤ)
    (hs : ∀ i j, M i j = M j i) (hz : c = true → M 0 0 = 0) :
    ∃ z : Slot d c → ℤ, ∀ i j, ∑ b, block d c b i j * z b = M i j := by
  refine ⟨fun k => Sym2.lift ⟨M,hs⟩ k.val, fun i j => ?_⟩
  unfold block
  by_cases hp : ¬(c = true ∧ s(i,j) = s(0,0))
  · let b : Slot d c := ⟨s(i,j),hp⟩
    rw [Finset.sum_eq_single b]
    · simp [b]
    · intro k _ hk
      rw [ite_eq_right (fun e => hk (Subtype.ext e.symm)), zero_mul]
    · simp
  · push Not at hp
    have he := congrArg (Sym2.lift ⟨M,hs⟩) hp.2
    change M i j = M 0 0 at he
    rw [he, hz hp.1]
    exact Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (fun e => k.property ⟨hp.1,e.symm.trans hp.2⟩), zero_mul]

def shiftPair (p : Equiv.Perm (Index d)) : Bool → Option (Index d) → Index d → ℤ
  | false, none, _ => 0
  | true, none, x => if x = p 0 then 1 else 0
  | false, some i, x => if x = p i then 1 else 0
  | true, some i, x => if h : i.val+1 < d+2 then
      (if x = p ⟨i.val+1,h⟩ then 1 else 0) else 0

theorem solve_read (p : Equiv.Perm (Index d)) (v : Index d → ℤ) (T : Cell d → ℤ)
    (hz : c = true → low v T (p.symm 0) (p.symm 0) = 0 ∧
      high v T (p.symm 0) (p.symm 0) = 0) :
    ∃ z : Bool → Slot d c → ℤ,
      (∀ i j, ∑ o, block d c o i j * z true o = high v T (p.symm i) (p.symm j)) ∧ ∀ j,
      action (block d c) (shiftPair p) z none (p j) = v j ∧
      ∀ i, action (block d c) (shiftPair p) z (some i) (p j) = T (i,j) := by
  obtain ⟨a,ha⟩ := encode c (fun i j => low v T (p.symm i) (p.symm j))
    (fun _ _ => low_symm _ _ _ _) (fun h => (hz h).1)
  obtain ⟨b,hb⟩ := encode c (fun i j => high v T (p.symm i) (p.symm j))
    (fun _ _ => high_symm _ _ _ _) (fun h => (hz h).2)
  refine ⟨fun b' => if b' then b else a, hb, fun j => ⟨?_,fun i => ?_⟩⟩
  · simp [action, shiftPair, ite_mul, hb, high_row]
  · by_cases h : i.val+1 < d+2 <;>
      simp [action, shiftPair, ite_mul, ha, hb, low, up]


theorem solve_pair (p : Equiv.Perm (Index d)) (v : Index d → ℤ) (T : Cell d → ℤ)
    (hz : c = true → low v T (p.symm 0) (p.symm 0) = 0 ∧
      high v T (p.symm 0) (p.symm 0) = 0) :
    ∃ z : Bool → Slot d c → ℤ, ∀ j,
      action (block d c) (shiftPair p) z none (p j) = v j ∧
      ∀ i, action (block d c) (shiftPair p) z (some i) (p j) = T (i,j) := by
  obtain ⟨z,_,hz⟩ := solve_read p v T hz
  exact ⟨z,hz⟩

theorem pair_ordinary (d : ℕ) : Rect (block d false) 2 (d+3) := by
  suffices Covers (block d false) Bool (Option (Index d)) from this.rect (by simp) (by simp [Index])
  refine ⟨shiftPair (Equiv.refl _),fun T => ?_⟩
  obtain ⟨z,hz⟩ := solve_pair (c := false) (Equiv.refl _) (T none)
    (fun ⟨i,j⟩ => T (some i) j) (by simp)
  refine ⟨z,?_⟩
  rintro (_|i) j
  · exact (hz j).1
  · exact (hz j).2 i

theorem pair_base (d : ℕ) (c : Bool) : Rect (block d c) 2 (d+2) := by
  suffices Covers (block d c) Bool (Index d) from this.rect (by simp) (by simp [Index])
  refine ⟨fun j i => shiftPair (Equiv.refl _) j (some i),fun T => ?_⟩
  obtain ⟨z,hz⟩ := solve_pair (c := c) (Equiv.refl (Index d))
    (fun j => if j = 1 then T 0 0 else 0) (fun ⟨i,j⟩ => T i j) (by
      simp [low, up, high, front, Fin.ext_iff])
  exact ⟨z,fun i j => (hz j).2 i⟩

end IntegralSlices
