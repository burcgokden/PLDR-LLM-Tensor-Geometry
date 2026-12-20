module

public import SliceCore.Triple

/-! In even width the last column of the three-label system has one additional
row. This realizes the floor of the one-step dimension bound. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Path

variable {d k : ℕ} {G : Type} [AddCommGroup G]
abbrev Letters (k : ℕ) := Option (Vertex k ⊕ Edge k)
abbrev Outputs (k : ℕ) := Option (Vertex k × Fin 3)

def terminal (e : Letters k ≃ Index d) (j : Fin 3) (u : Outputs k) (x : Index d) : ℤ :=
  match e.symm x, u with
  | some (.inl i), some (b,t) => if b = i ∧ t = j then 1 else 0
  | some (.inr a), some (b,t) =>
    (if b = a.castSucc then left ℤ (Pi.single t 1) j else 0) +
    (if b = a.succ then right ℤ (Pi.single t 1) j else 0)
  | none, some (b,t) =>
    (if b = Fin.last k then left ℤ (Pi.single t 1) j else 0) -
    (if b = 0 ∧ t = 0 ∧ j = 1 then 1 else 0)
  | none, none => if j = 2 then 1 else 0
  | _, none => 0

def val (Z : Outputs k → Index d → G) (i : Vertex k) (y : Index d) (t : Fin 3) :=
  Z (some (i,t)) y

theorem vertexVal (e : Letters k ≃ Index d) (Z : Outputs k → Index d → G)
    (i : Vertex k) (y : Index d) :
    test (terminal e) Z (e (some (.inl i))) y = val Z i y := by
  funext j
  simp [test,terminal,val,Fintype.sum_option,Fintype.sum_prod_type,ite_and,ite_smul]

theorem edgeVal (e : Letters k ≃ Index d) (Z : Outputs k → Index d → G)
    (a : Edge k) (y : Index d) :
    test (terminal e) Z (e (some (.inr a))) y =
      left G (val Z a.castSucc y) + right G (val Z a.succ y) := by
  funext j
  fin_cases j <;>
    simp [test,terminal,val,Fintype.sum_option,Fintype.sum_prod_type,left,right,Pi.single_apply,
      add_smul,Finset.sum_add_distrib,ite_smul]

theorem lastVal (e : Letters k ≃ Index d) (Z : Outputs k → Index d → G) (y : Index d) :
    test (terminal e) Z (e none) y =
      ![val Z (Fin.last k) y 1, val Z (Fin.last k) y 2 - val Z 0 y 0, Z none y] := by
  funext j
  fin_cases j <;>
    simp [test,terminal,val,Fintype.sum_option,Fintype.sum_prod_type,left,Pi.single_apply,ite_smul,
      sub_smul,Finset.sum_sub_distrib,ite_and]

theorem terminal_solve (e : Letters k ≃ Index d) (T : Outputs k → Index d → ℤ) :
    ∃ z : Fin 3 → Slot d false → ℤ, ∀ u y, action (block d false) (terminal e) z u y = T u y := by
  revert T
  apply block_solve (terminal e)
  intro G _ Z hd ho
  let v (i : Vertex k) := e (some (.inl i))
  let u (a : Edge k) := e (some (.inr a))
  let X (i j : Vertex k) := val Z i (v j)
  let Y (i : Vertex k) (a : Edge k) := val Z i (u a)
  have diag (i : Vertex k) : X i i = 0 :=
    (vertexVal e Z i _).symm.trans (hd _ (by simp))
  have skew (i j : Vertex k) : X i j = -X j i := by
    by_cases hij : i = j
    · subst j; rw [diag,neg_zero]
    have h := ho (v i) (v j) (by simp [v,hij])
    unfold v at h
    rw [vertexVal,vertexVal] at h
    exact eq_neg_of_add_eq_zero_left h
  have mix (i : Vertex k) (a : Edge k) :
      Y i a = left G (X i a.castSucc) + right G (X i a.succ) := by
    have h := ho (v i) (u a) (by simp [v,u])
    unfold v u at h
    rw [vertexVal,edgeVal] at h
    change Y i a + (left G (X a.castSucc i) + right G (X a.succ i)) = 0 at h
    rw [skew a.castSucc i, skew a.succ i, map_neg, map_neg, ← neg_add, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have loop (a : Edge k) : left G (Y a.castSucc a) + right G (Y a.succ a) = 0 :=
    (edgeVal e Z a _).symm.trans (hd _ (by simp))
  have edge (a b : Edge k) (h : a ≠ b) :
      left G (Y a.castSucc b) + right G (Y a.succ b) +
        (left G (Y b.castSucc a) + right G (Y b.succ a)) = 0 := by
    have r := ho (u a) (u b) (by simp [u,h])
    unfold u at r
    rw [edgeVal,edgeVal] at r
    exact r
  obtain ⟨hx,hy⟩ := zero _ _ (commutator G) X Y diag skew mix loop edge
  have top (i : Vertex k) : val Z i (e none) = - ![0,0,Z none (v i)] := by
    have h := ho (v i) (e none) (by simp [v])
    rw [show test (terminal e) Z (v i) _ = _ from vertexVal e Z i _, lastVal,
      show val Z (Fin.last k) (v i) = 0 from hx _ _,show val Z 0 (v i) = 0 from hx _ _] at h
    simp only [Pi.zero_apply,sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have bottom (a : Edge k) : Z none (v a.castSucc) = 0 ∧ Z none (u a) = 0 := by
    have h := ho (u a) (e none) (by simp [u])
    rw [show test (terminal e) Z (u a) _ = _ from edgeVal e Z a _, lastVal,
      show val Z (Fin.last k) (u a) = 0 from hy _ _,show val Z 0 (u a) = 0 from hy _ _, top,top] at h
    exact ⟨by simpa [left,right] using congrFun h 1, by simpa [left,right] using congrFun h 2⟩
  have last := hd (e none) (by simp)
  rw [lastVal,top,top] at last
  have all (i : Vertex k) : Z none (v i) = 0 := by
    induction i using Fin.lastCases with
    | last => simpa using congrFun last 1
    | cast i => exact (bottom i).1
  intro r y
  obtain ⟨a,rfl⟩ := e.surjective y
  rcases r with _|⟨i,j⟩ <;> rcases a with _|(i'|a)
  · simpa using congrFun last 2
  · exact all i'
  · exact (bottom a).2
  · have h := top i
    rw [all] at h
    change val Z i (e none) j = 0
    rw [h]
    fin_cases j <;> simp
  · exact congrFun (hx i i') j
  · exact congrFun (hy i a) j

theorem even_triple (d k : ℕ) (hw : d+2 = 2*(k+1)) :
    Rect (block d false) 3 (3*(k+1)+1) := by
  let e : Letters k ≃ Index d :=
    Fintype.equivOfCardEq (by simp [Letters,Index,Vertex,Edge]; omega)
  suffices Covers (block d false) (Fin 3) (Outputs k) by
    exact this.rect (by simp) (by simp [Outputs,Vertex,Nat.mul_comm])
  exact ⟨terminal e,terminal_solve e⟩

end IntegralSlices.Path
