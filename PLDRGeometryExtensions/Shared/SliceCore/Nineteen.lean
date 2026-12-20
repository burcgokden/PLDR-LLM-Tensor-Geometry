module

public import SliceCore.NineteenEdge
public import SliceCore.Wide

/-! Two pairs and a triple share one boundary row. Its last twelve
coordinates give the twelve homogeneous solutions for the four-row map. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Nineteen
open Finset Matrix IntegralSlices.Path

abbrev J := Fin 3 ⊕ Bool × Bool
abbrev All := Row 8 ⊕ Bool × Option I
def o : All := .inl (0,2)
abbrev Q := {q : All // q ≠ o}

def A (j : J) (q : All) (x : I) : ℤ :=
  match j,q with
  | .inl t,.inl u => C t u x
  | .inr (a,t),.inr (b,u) => if a=b then shiftPair (p b) t u x else 0
  | _,_ => 0
def b : All → ℤ := Sum.elim mark (fun z => if z.2 = none then 1 else 0)
def L (j : J) (q : Q) (x : I) := A j q.val x - b q.val * A j o x
def read (u : Fin 4) (x : I) (j : J) (_ : Unit) (i : I) : ℤ :=
  if u = row x ∧ j = .inr (side x,true) ∧ i = p (side x) (offset x) then 1 else 0

def delta (t : T) (i : I) : ℤ := if i = letter t then 1 else 0
def P (X : All → I → ℤ) (a : Bool) (x : Cell 17) := X (.inr (a,some x.1)) (p a x.2)
def w (X : All → I → ℤ) (a : Bool) := X (.inr (a,none))

def assign (X : All → I → ℤ) (t : T) (i : I) :=
  if i=3 then P X false (1,0) - P X false (0,1) - w X false 3
  else if i=4 then P X false (1,1) - P X false (0,2) + P X false (2,0) - w X false 4
  else if i=5 then P X true (1,0) - P X true (0,1) - w X true 5
  else if i=6 then P X true (1,1) - P X true (0,2) + P X true (2,0) - w X true 6
  else delta t i

theorem raw (X : All → I → ℤ) (t : T) : ∃ (z : J → O → ℤ) (f : I → ℤ),
    (∀ u y, action V A z u y = X u y + b u * f y) ∧
    (X = 0 → ∀ u x y, action V (read u x) z () y =
      if u = row x then high (fun j => delta t (p (side x) j)) (fun _ : Cell 17 => 0)
        (offset x) ((p (side x)).symm y) else 0) := by
  obtain ⟨z,f,hf,hz⟩ := spare_at (d := 17) (k := 8) e 0 rfl rfl rfl rfl
    (fun q => X (.inl q)) (assign X t)
  let v (a : Bool) (y : I) := w X a y + f y
  have ok (a : Bool) :
      low (fun j => v a (p a j)) (P X a) ((p a).symm 0) ((p a).symm 0) = 0 ∧
      high (fun j => v a (p a j)) (P X a) ((p a).symm 0) ((p a).symm 0) = 0 := by
    have h3 := hf 3 (by decide)
    have h4 := hf 4 (by decide)
    have h5 := hf 5 (by decide)
    have h6 := hf 6 (by decide)
    cases a <;> norm_num [p,p0,p1,low,high,up,front,extend,v,h3,h4,h5,h6,assign]
  choose z' hh hz' using fun a => solve_read (c := true) (p a) (fun j => v a (p a j))
    (P X a) (fun _ => ok a)
  refine ⟨Sum.elim z (fun x => z' x.1 x.2),f,?_,?_⟩
  · rintro (u|⟨a,_|i⟩) y
    · simpa [action,J,A,b,C,Fintype.sum_sum_type,Fintype.sum_prod_type] using hz u y
    · obtain ⟨j,rfl⟩ := (p a).surjective y
      simpa [action,J,A,b,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,v,w] using (hz' a j).1
    · obtain ⟨j,rfl⟩ := (p a).surjective y
      simpa [action,J,A,b,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,P] using (hz' a j).2 i
  · intro hX u x y
    have ef : f = delta t := by
      have H := first_three z f (by simpa [hX] using hz)
      funext i
      by_cases h : 3 ≤ i.val
      · rw [hf _ h]
        have h0 (i : I) (he : i.val < 7) : delta t i = 0 := by
          simp [delta,letter,Fin.ext_iff]; omega
        by_cases e3 : i = 3
        · subst i; norm_num [assign,hX,P,w,h0 3 (by decide)]
        by_cases e4 : i = 4
        · subst i; norm_num [assign,hX,P,w,h0 4 (by decide)]
        by_cases e5 : i = 5
        · subst i; norm_num [assign,hX,P,w,h0 5 (by decide)]
        by_cases e6 : i = 6
        · subst i; norm_num [assign,hX,P,w,h0 6 (by decide)]
        simp [assign,e3,e4,e5,e6]
      · have el : i=0 ∨ i=1 ∨ i=2 := by
          have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
          exact hi.imp Fin.ext (Or.imp Fin.ext Fin.ext)
        rcases el with rfl|rfl|rfl <;> simp [H,delta,letter,Fin.ext_iff] <;> omega
    have eq : (fun j => v (side x) (p (side x) j)) = fun j => delta t (p (side x) j) := by
      simp [v,w,hX,ef]
    have h := hh (side x) (p (side x) (offset x)) y
    rw [eq,Equiv.symm_apply_apply] at h
    have hd : P X (side x) = fun _ => 0 := by funext a; simp [P,hX]
    rw [hd] at h
    by_cases hu : u = row x <;> simp [action,read,hu,ite_and,ite_mul,V,h]

theorem signal (t : T) (a : Equiv.Perm I) (i j : I) :
    high (fun s => delta t (a s)) (fun _ : Cell 17 => 0) i j =
      if i.val + j.val = (a.symm (letter t)).val then 1 else 0 := by
  have z (m n : ℕ) :
      front (fun s => delta t (a s)) (fun _ : Cell 17 => 0) m n =
        if m + n = (a.symm (letter t)).val then 1 else 0 := by
    induction m generalizing n with
    | zero =>
      rw [front]
      split
      · simp [delta,← Equiv.eq_symm_apply,Fin.ext_iff]
      · split_ifs <;> omega
    | succ m ih =>
      rw [front]
      split
      · simp [extend,ih,show m+1+n=m+(n+1) by omega]
      · split_ifs <;> omega
  unfold high
  rw [z,min_add_max]

theorem primary (T' : Q → I → ℤ) : ∃ z, ∀ u y, action V L z u y = T' u y := by
  obtain ⟨z,f,hz,_⟩ := raw (fun q y => if h : q ≠ o then T' ⟨q,h⟩ y else 0) 0
  refine ⟨z,fun u y => ?_⟩
  have e' : action V A z u.val y - b u.val * action V A z o y = T' u y := by
    rw [hz,hz,show b o = 1 by simp [b,o,mark]]
    simp [u.property]
  simpa only [action,L,sub_mul,sum_sub_distrib,mul_sum,mul_assoc] using e'

theorem element (t : T) : ∃ z, (∀ u y, action V L z u y = 0) ∧
    ∀ u x y, action V (read u x) z () y = B t (u,y) x := by
  obtain ⟨z,f,hz,hg⟩ := raw 0 t
  refine ⟨z,fun u y => ?_,fun u x y => ?_⟩
  · have e' : action V A z u.val y - b u.val * action V A z o y = 0 := by
      rw [hz,hz,show b o = 1 by simp [b,o,mark]]
      simp
    simpa only [action,L,sub_mul,sum_sub_distrib,mul_sum,mul_assoc] using e'
  · rw [hg rfl,signal]
    unfold B pick
    dsimp only
    by_cases le : (offset x).val ≤ ((p (side x)).symm (letter t)).val
    · rw [ite_eq_left le]
      have equiv (a : Equiv.Perm I) (v : I) : a v = y ↔ v.val = (a.symm y).val :=
        a.eq_symm_apply.symm.trans Fin.ext_iff
      simp only [Option.some.injEq,Prod.mk.injEq,equiv]
      split_ifs <;> omega
    · rw [ite_eq_right le]
      simp
      intros
      omega

theorem two : Rect (joined V V) 7 690 := by
  have hc : Fintype.card Q = 69 := by
    simp [Q,All,Row,Vertex,I,Index]
  have h : Covers V Q (Fin 686) :=
    Covers.labels (boosted (d := 17) (by decide) true 69 (by decide)) (Fintype.equivFinOfCardEq hc)
  exact (Several.close L read B element four primary h).rect (by simp [J]) (by simp)

theorem three : Realizes 17 true 3 (ceiling 17 true 3) := by
  have a : Rect (words V 2) 7 690 := by
    apply Covers.relabel two (finTwoArrowEquiv O).symm (finTwoArrowEquiv I).symm
    intro b' x y
    simp [joined,words,Fin.prod_univ_two,finTwoArrowEquiv]
  have h := (a.compose (boosted (d := 17) (by decide) true 690 (by decide))).relabel _ _ (flip_word _ 2)
  exact Rect.realize h (by decide +kernel)

end IntegralSlices.Nineteen
