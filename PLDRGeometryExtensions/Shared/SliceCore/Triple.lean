module

public import SliceCore.Path

/-! An exact three-label rectangular construction in every odd width. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
namespace Path

variable {d k : ℕ} {G : Type} [AddCommGroup G]
abbrev Vertex (k : ℕ) := Fin (k+1)
abbrev Edge (k : ℕ) := Fin k

def frame (e : Vertex k ⊕ Edge k ≃ Index d)
    (j : Fin 3) (u : Vertex k × Fin 3) (x : Index d) : ℤ :=
  match e.symm x with
  | .inl i => if u.1 = i ∧ u.2 = j then 1 else 0
  | .inr a =>
    (if u.1 = a.castSucc then left ℤ (Pi.single u.2 1) j else 0) +
    (if u.1 = a.succ then right ℤ (Pi.single u.2 1) j else 0)

theorem on_vertex (e : Vertex k ⊕ Edge k ≃ Index d)
    (Z : Vertex k × Fin 3 → Index d → G) (i : Vertex k) (y : Index d) :
    test (frame e) Z (e (.inl i)) y = fun j => Z (i,j) y := by
  funext j
  simp [test, frame, Fintype.sum_prod_type, ite_and, ite_smul]

theorem on_edge (e : Vertex k ⊕ Edge k ≃ Index d)
    (Z : Vertex k × Fin 3 → Index d → G) (a : Edge k) (y : Index d) :
    test (frame e) Z (e (.inr a)) y =
      left G (fun j => Z (a.castSucc,j) y) + right G (fun j => Z (a.succ,j) y) := by
  funext j
  simp only [test, frame, Fintype.sum_prod_type, Equiv.symm_apply_apply, add_smul,
    Finset.sum_add_distrib, ite_smul, zero_smul]
  fin_cases j <;>
    simp [left, right, Pi.single_apply]

theorem triple (d k : ℕ) (hw : d+2 = 2*k+1) :
    Rect (block d false) 3 (3*(k+1)) := by
  let e : Vertex k ⊕ Edge k ≃ Index d :=
    Fintype.equivOfCardEq (by simp [Index,Vertex,Edge]; omega)
  suffices Covers (block d false) (Fin 3) (Vertex k × Fin 3) by
    exact this.rect (by simp) (by simp [Vertex,Nat.mul_comm])
  apply block_test (frame e)
  intro G _ Z hd ho
  let X (i j : Vertex k) (t : Fin 3) := Z (i,t) (e (.inl j))
  let Y (i : Vertex k) (a : Edge k) (t : Fin 3) := Z (i,t) (e (.inr a))
  have diag (i : Vertex k) : X i i = 0 :=
    (on_vertex e Z i _).symm.trans (hd _ (by simp))
  have skew (i j : Vertex k) : X i j = - X j i := by
    by_cases hij : i = j
    · subst j; rw [diag,neg_zero]
    have h := ho (e (.inl i)) (e (.inl j)) (by simp [hij])
    rw [on_vertex,on_vertex] at h
    exact eq_neg_of_add_eq_zero_left h
  have mix (i : Vertex k) (a : Edge k) :
      Y i a = left G (X i a.castSucc) + right G (X i a.succ) := by
    have h := ho (e (.inl i)) (e (.inr a)) (by simp)
    rw [on_vertex,on_edge] at h
    change Y i a + (left G (X a.castSucc i) + right G (X a.succ i)) = 0 at h
    rw [skew a.castSucc i, skew a.succ i, map_neg, map_neg, ← neg_add, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have loop (a : Edge k) :
      left G (Y a.castSucc a) + right G (Y a.succ a) = 0 :=
    (on_edge e Z a _).symm.trans (hd _ (by simp))
  have edge (a b : Edge k) (h : a ≠ b) :
      left G (Y a.castSucc b) + right G (Y a.succ b) +
        (left G (Y b.castSucc a) + right G (Y b.succ a)) = 0 := by
    have r := ho (e (.inr a)) (e (.inr b)) (by simp [h])
    rw [on_edge,on_edge] at r
    exact r
  obtain ⟨hx,hy⟩ := zero _ _ (commutator G) X Y diag skew mix loop edge
  rintro ⟨i,t⟩ y
  obtain ⟨j,rfl⟩ := e.surjective y
  cases j with
  | inl a => exact congrFun (hx i a) t
  | inr a => exact congrFun (hy i a) t

end Path

/-- Odd widths allow exact expansion by (width + 1) / 2 for every input
multiplicity except one. Pairs and triples generate those multiplicities. -/
theorem odd_step (d k m : ℕ) (hw : d+2 = 2*k+1) (hm : 2 ≤ m) :
    Rect (block d false) m (m*(k+1)) := by
  have h : Rect (block d false) 2 (2*(k+1)) := by
    rw [show 2*(k+1) = d+3 by omega]
    exact pair_ordinary _
  by_cases e : m % 2 = 0
  · simpa only [← Nat.mul_assoc, show m/2*2 = m by omega] using h.scale (m/2)
  · let a := (m-3)/2
    have eq : 3+a*2 = m := by unfold a; omega
    simpa only [← Nat.mul_assoc, ← Nat.add_mul, eq] using (Path.triple d k hw).add (h.scale a)

end IntegralSlices
