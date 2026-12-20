module

public import SliceCore.Augment

/-! In an odd alphabet the omitted loop can be placed on the first edge.
Three coordinates of one spare row restore the loop in the dual argument. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Path
open Finset
variable {d k : ℕ}

abbrev Row (k : ℕ) := Vertex (k+1) × Fin 3

def mark (q : Row k) : ℤ :=
  (if q = (0,2) then 1 else 0) + (if q = (1,0) then 1 else 0)

theorem spare_at (e : Vertex (k+1) ⊕ Edge (k+1) ≃ Index d)
    (a : Edge (k+1)) (ha : a = 0)
    (he : e (.inr a) = 0) (hv : (e (.inl a.castSucc)).val = 1)
    (hw' : (e (.inl a.succ)).val = 2)
    (T : Row k → Index d → ℤ) (g : Index d → ℤ) :
    ∃ (z : Fin 3 → Slot d true → ℤ) (f : Index d → ℤ),
      (∀ i : Index d, 3 ≤ i.val → f i = g i) ∧
      ∀ u y, action (block d true) (frame e) z u y = T u y + mark u * f y := by
  subst a
  let a : Edge (k+1) := 0
  let B := {y : Index d // y.val < 3}
  let D (b : B) (q : Row k) (y : Index d) := if b.val = y then mark q else 0
  suffices ∃ (z : Fin 3 → Slot d true → ℤ) (v : B → ℤ), ∀ u y,
      action (block d true) (frame e) z u y =
        T u y + mark u * g y + ∑ b, D b u y * v b by
    obtain ⟨z,v,h⟩ := this
    refine ⟨z, fun y => g y + ∑ b : B, if b.val = y then v b else 0,?_,?_⟩
    · intro y hy
      have n (b : B) : b.val ≠ y := by
        intro e'
        have hb := b.property
        rw [e'] at hb
        omega
      simp [n]
    · intro u y
      rw [h, mul_add, add_assoc, Finset.mul_sum]
      simp only [D,ite_mul,mul_ite,zero_mul,mul_zero]
  apply augment
  intro G _ Z hd ho hs
  have spareEq (y : Index d) (hy : y.val < 3) : Z (0,2) y + Z (1,0) y = 0 := by
    simpa [D,mark,ite_smul,add_smul,sum_add_distrib] using hs ⟨y,hy⟩
  let X (i j : Vertex (k+1)) (t : Fin 3) := Z (i,t) (e (.inl j))
  let Y (i : Vertex (k+1)) (a : Edge (k+1)) (t : Fin 3) := Z (i,t) (e (.inr a))
  have diag (i : Vertex (k+1)) : X i i = 0 :=
    (on_vertex e Z i _).symm.trans (hd _ (by rw [← he]; simp))
  have skew (i j : Vertex (k+1)) : X i j = - X j i := by
    by_cases hij : i = j
    · subst j; rw [diag,neg_zero]
    have h := ho (e (.inl i)) (e (.inl j)) (by simp [hij])
    rw [on_vertex,on_vertex] at h
    exact eq_neg_of_add_eq_zero_left h
  have mix (i : Vertex (k+1)) (a : Edge (k+1)) :
      Y i a = left G (X i a.castSucc) + right G (X i a.succ) := by
    have h := ho (e (.inl i)) (e (.inr a)) (by simp)
    rw [on_vertex,on_edge] at h
    change Y i a + (left G (X a.castSucc i) + right G (X a.succ i)) = 0 at h
    rw [skew a.castSucc i, skew a.succ i, map_neg, map_neg, ← neg_add, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have first : X a.castSucc a.succ = 0 := by
    have p := spareEq (e (.inl a.castSucc)) (by rw [hv]; decide)
    have q := spareEq (e (.inl a.succ)) (by rw [hw']; decide)
    have r := spareEq (e (.inr a)) (by rw [he]; simp)
    change X a.castSucc a.castSucc 2 + X a.succ a.castSucc 0 = 0 at p
    change X a.castSucc a.succ 2 + X a.succ a.succ 0 = 0 at q
    change Y a.castSucc a 2 + Y a.succ a 0 = 0 at r
    simp only [diag,skew a.succ a.castSucc,Pi.neg_apply,Pi.zero_apply,zero_add,neg_eq_zero] at p
    simp only [diag,Pi.zero_apply,add_zero] at q
    simp [mix,diag,skew a.succ a.castSucc,left,right,p] at r
    funext t'
    fin_cases t' <;> assumption
  have loop (b : Edge (k+1)) :
      left G (Y b.castSucc b) + right G (Y b.succ b) = 0 := by
    by_cases h : b = a
    · subst b; simp [mix,diag,first,skew a.succ a.castSucc]
    exact (on_edge e Z b _).symm.trans (hd _ (by rw [← he]; simp; exact h))
  have edge (a b : Edge (k+1)) (h : a ≠ b) :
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

theorem spare (hw : d+2 = 2*(k+1)+1) :
    ∃ A : Fin 3 → Row k → Index d → ℤ,
      ∀ (T : Row k → Index d → ℤ) (g : Index d → ℤ),
      ∃ (z : Fin 3 → Slot d true → ℤ) (f : Index d → ℤ),
        (∀ i : Index d, 3 ≤ i.val → f i = g i) ∧
        ∀ u y, action (block d true) A z u y = T u y + mark u * f y := by
  let t : Vertex (k+1) ⊕ Edge (k+1) ≃ Index d :=
    Fintype.equivOfCardEq (by simp [Index,Vertex,Edge]; omega)
  let a : Edge (k+1) := 0
  let i : Index d := ⟨1,by omega⟩
  let j : Index d := ⟨2,by omega⟩
  obtain ⟨e,he,hv,hw'⟩ := place t (.inr a) (.inl a.castSucc) (.inl a.succ) 0 i j
    (by simp) (by simp) (by simp [Fin.ext_iff]) (by simp [i])
    (by simp [j,Fin.ext_iff]) (by simp [i,j,Fin.ext_iff])
  exact ⟨frame e,spare_at e a rfl he (by rw [hv]) (by rw [hw'])⟩

end IntegralSlices.Path
