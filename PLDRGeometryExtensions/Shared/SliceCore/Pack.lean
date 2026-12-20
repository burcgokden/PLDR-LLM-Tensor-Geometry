module

public import SliceCore.Capacity

/-! Recover one extra row for each pair of labels, then take differences
of those rows. A shared free row satisfies the deleted-corner constraints. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Finset

variable {d g : ℕ}

/-- The missing corner fixes just two entries in the boundary row.
We can put those at (0,1), or at any pair from (2,3),(4,5),... . -/
theorem reserve (hd : 2 ≤ d) (a : ℕ) (ha : 2*a+1 < d+2) :
    ∃ p : Equiv.Perm (Index d), ∀ T : Cell d → ℤ, ∃ r s : ℤ,
      ∀ v : Index d → ℤ, v ⟨2*a,by omega⟩ = r → v ⟨2*a+1,ha⟩ = s →
        low (fun j => v (p j)) T (p.symm 0) (p.symm 0) = 0 ∧
        high (fun j => v (p j)) T (p.symm 0) (p.symm 0) = 0 := by
  by_cases h : a = 0
  · subst a
    refine ⟨Equiv.refl _, fun T => ⟨0,T (0,0),?_⟩⟩
    intro v h0 h1
    change v 0 = 0 at h0
    change v 1 = T (0,0) at h1
    simp [low, up, high, front, h0, h1]
  let one : Index d := ⟨1,by omega⟩
  let two : Index d := ⟨2,by omega⟩
  let three : Index d := ⟨3,by omega⟩
  let i : Index d := ⟨2*a,by omega⟩
  let j : Index d := ⟨2*a+1,ha⟩
  let p := ((Equiv.swap 0 one).trans (Equiv.swap two i)).trans (Equiv.swap three j)
  have p1 : p one = 0 := by
    simp only [p,Equiv.trans_apply]
    rw [Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (x := 0) (a := two) (b := i),
      Equiv.swap_apply_of_ne_of_ne (x := 0) (a := three) (b := j)] <;>
      simp [Fin.ext_iff,two,three,i,j]
    omega
  have p2 : p two = i := by
    simp only [p,Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := two) (a := 0) (b := one),
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (x := i) (a := three) (b := j)] <;>
      simp [Fin.ext_iff,one,two,three,i,j]
    omega
  have p3 : p three = j := by
    simp only [p,Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (x := three) (a := 0) (b := one),
      Equiv.swap_apply_of_ne_of_ne (x := three) (a := two) (b := i),
      Equiv.swap_apply_left] <;>
      simp [Fin.ext_iff,one,two,three,i]
    omega
  refine ⟨p,fun T => ⟨T (one,0)-T (0,one), T (one,one)-T (0,two)+T (two,0),?_⟩⟩
  intro v hi hj
  rw [show p.symm 0 = one from p.symm_apply_eq.mpr p1.symm]
  have vi : v (p two) = T (one,0)-T (0,one) := p2.symm ▸ hi
  have vj : v (p three) = T (one,one)-T (0,two)+T (two,0) := p3.symm ▸ hj
  have h2 : 2 < d+2 := by omega
  have h3 : 3 < d+2 := by omega
  dsimp [one,two,three] at vi vj ⊢
  norm_num [low,high,up,front,extend,h2,h3,vi,vj]

/-- A group of p positive pairs needs to sacrifice just one boundary row
when 2p is no larger than the width. -/
theorem pack (hd : 2 ≤ d) (hg : 2*(g+1) ≤ d+2) :
    Rect (block d true) (2*(g+1)) ((g+1)*(d+2)+g) := by
  classical
  have h (a : Fin (g+1)) := reserve hd a.val (by omega)
  choose p hp using h
  let A (a : Fin (g+1)) := shiftPair (p a)
  let Q := (Fin (g+1) × Index d) ⊕ Fin g
  let L : (Fin (g+1) × Bool) → Q → Index d → ℤ := fun ab q x =>
    match q with
    | .inl (i,u) => if ab.1 = i then A i ab.2 (some u) x else 0
    | .inr i => (if ab.1 = i.succ then A i.succ ab.2 none x else 0) -
                 (if ab.1 = 0 then A 0 ab.2 none x else 0)
  suffices Covers (block d true) (Fin (g+1) × Bool) Q by
    exact this.rect (by simp [Nat.mul_comm]) (by simp [Q,Index])
  refine ⟨L, fun T => ?_⟩
  let P (a : Fin (g+1)) (x : Cell d) := T (.inl (a,x.1)) (p a x.2)
  let w : Fin (g+1) → Index d → ℤ := Fin.cases 0 (fun i => T (.inr i))
  choose r s hrs using fun a => hp a (P a)
  let tag : Fin (g+1) × Bool → Index d := fun ⟨a,b⟩ =>
    if b then ⟨2*a.val+1,by omega⟩ else ⟨2*a.val,by omega⟩
  have inj : Function.Injective tag := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ e
    cases b <;> cases b' <;> simp [tag,Fin.ext_iff] at e ⊢ <;> omega
  let t (x : Fin (g+1) × Bool) := (if x.2 then s x.1 else r x.1) - w x.1 (tag x)
  let f : Index d → ℤ := Function.extend tag t 0
  have ef (x) : f (tag x) = t x := inj.extend_apply t 0 x
  let v (a : Fin (g+1)) (y : Index d) := w a y + f y
  have ok (a : Fin (g+1)) := hrs a (v a)
    (by
      change w a (tag (a,false)) + f (tag (a,false)) = r a
      exact (congrArg (w a (tag (a,false)) + ·) (ef (a,false))).trans (by simp [t]))
    (by
      change w a (tag (a,true)) + f (tag (a,true)) = s a
      exact (congrArg (w a (tag (a,true)) + ·) (ef (a,true))).trans (by simp [t]))
  choose z hz using fun a => solve_pair (c := true) (p a) (fun j => v a (p a j)) (P a)
    (fun _ => ok a)
  have top (a : Fin (g+1)) (y : Index d) :
      action (block d true) (A a) (z a) none y = v a y := by
    obtain ⟨j,rfl⟩ := (p a).surjective y
    exact (hz a j).1
  refine ⟨fun ab => z ab.1 ab.2, ?_⟩
  rintro (⟨a,i⟩ | i) y
  · obtain ⟨j,rfl⟩ := (p a).surjective y
    simpa [action,L,A,P,Fintype.sum_prod_type,ite_mul] using (hz a j).2 i
  · have e : action (block d true) (A i.succ) (z i.succ) none y -
        action (block d true) (A 0) (z 0) none y = T (.inr i) y := by
      rw [top,top]
      simp [v,w]
    simpa [action,L,Fintype.sum_prod_type,ite_mul,sub_mul,Finset.sum_sub_distrib] using e

end IntegralSlices
