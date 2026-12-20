module

public import SliceCore.Spare
public import SliceCore.Pack

/-! A triple and any admissible number of pairs can use one common spare row. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Finset IntegralSlices.Path
variable {d g k : ℕ}

theorem drop_row {O I J Q : Type} [Fintype O] [Fintype I] [Fintype J] [Fintype Q]
    {V : Slice O I} (A : J → Q → I → ℤ) (b : Q → ℤ) (o : Q) (hb : b o = 1)
    (h : ∀ T : Q → I → ℤ, ∃ (z : J → O → ℤ) (f : I → ℤ),
      ∀ u y, action V A z u y = T u y + b u * f y) :
    Rect V (Fintype.card J) (Fintype.card Q - 1) := by
  classical
  suffices Covers V J {q : Q // q ≠ o} from this.rect rfl (by simp)
  refine ⟨fun j u x => A j u.val x - b u.val * A j o x, fun T => ?_⟩
  obtain ⟨z,f,hz⟩ := h (fun q y => if e : q ≠ o then T ⟨q,e⟩ y else 0)
  refine ⟨z,fun u y => ?_⟩
  have e : action V A z u.val y - b u.val * action V A z o y = T u y := by
    rw [hz,hz,hb]
    simp [u.property]
  simpa only [action,sub_mul,sum_sub_distrib,mul_sum,mul_assoc] using e

theorem reserve3 (a : ℕ) (ha : 2*a+4 < d+2) :
    ∃ p : Equiv.Perm (Index d), ∀ T : Cell d → ℤ, ∃ r s : ℤ,
      ∀ v : Index d → ℤ, v ⟨2*a+3,by omega⟩ = r → v ⟨2*a+4,ha⟩ = s →
        low (fun j => v (p j)) T (p.symm 0) (p.symm 0) = 0 ∧
        high (fun j => v (p j)) T (p.symm 0) (p.symm 0) = 0 := by
  let one : Index d := ⟨1,by omega⟩
  let two : Index d := ⟨2,by omega⟩
  let three : Index d := ⟨3,by omega⟩
  let i : Index d := ⟨2*a+3,by omega⟩
  let j : Index d := ⟨2*a+4,ha⟩
  obtain ⟨p,p1,p2,p3⟩ := place (Equiv.refl _) one two three 0 i j
    (by simp [one,two,Fin.ext_iff]) (by simp [one,three,Fin.ext_iff])
    (by simp [two,three,Fin.ext_iff]) (by simp [i,Fin.ext_iff])
    (by simp [j,Fin.ext_iff]) (by simp [i,j,Fin.ext_iff])
  refine ⟨p,fun T => ⟨T (one,0)-T (0,one), T (one,one)-T (0,two)+T (two,0),?_⟩⟩
  intro v hi hj
  rw [show p.symm 0 = one from p.symm_apply_eq.mpr p1.symm]
  have vi : v (p two) = T (one,0)-T (0,one) := p2.symm ▸ hi
  have vj : v (p three) = T (one,one)-T (0,two)+T (two,0) := p3.symm ▸ hj
  have h2 : 2 < d+2 := by omega
  have h3 : 3 < d+2 := by omega
  dsimp [one,two,three] at vi vj ⊢
  norm_num [low,high,up,front,extend,h2,h3,vi,vj]

theorem odd_pack (hw : d+2 = 2*(k+1)+1) (hg : 3 + 2*g ≤ d+2) :
    Rect (block d true) (3+2*g) ((3+2*g)*(k+2)-1) := by
  classical
  obtain ⟨C,hC⟩ := spare hw
  choose p hp using fun a : Fin g => reserve3 (d := d) a.val (by omega)
  let Q := Row k ⊕ Fin g × Option (Index d)
  let J := Fin 3 ⊕ Fin g × Bool
  let A (j : J) (q : Q) (x : Index d) : ℤ :=
    match j,q with
    | .inl t,.inl u => C t u x
    | .inr (a,t),.inr (b,u) => if a = b then shiftPair (p b) t u x else 0
    | _,_ => 0
  let b : Q → ℤ := Sum.elim mark (fun z => if z.2 = none then 1 else 0)
  have hJ : Fintype.card J = 3+2*g := by simp [J,Nat.mul_comm]
  have hQ : Fintype.card Q = (3+2*g)*(k+2) := by
    simp only [Q, Row,Vertex,Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
      Fintype.card_fin,hw]
    ring
  rw [← hQ, ← hJ]
  refine drop_row A b (.inl (0,2)) (by simp [b,mark]) ?_
  intro T
  let P (a : Fin g) (x : Cell d) := T (.inr (a,some x.1)) (p a x.2)
  let w (a : Fin g) := T (.inr (a,none))
  choose r s hrs using fun a => hp a (P a)
  let tag : Fin g × Bool → Index d := fun ⟨a,t⟩ =>
    if t then ⟨2*a.val+4,by omega⟩ else ⟨2*a.val+3,by omega⟩
  have inj : Function.Injective tag := by
    rintro ⟨a,t⟩ ⟨a',t'⟩ e
    cases t <;> cases t' <;> simp [tag,Fin.ext_iff] at e ⊢ <;> omega
  let t (x : Fin g × Bool) := (if x.2 then s x.1 else r x.1) - w x.1 (tag x)
  obtain ⟨z,f,hf,hz⟩ := hC (fun u => T (.inl u)) (Function.extend tag t 0)
  have ef (x) : f (tag x) = t x :=
    (hf _ (by rcases x with ⟨_,_|_⟩ <;> simp [tag])).trans (inj.extend_apply t 0 x)
  let v (a : Fin g) (y : Index d) := w a y + f y
  have ok (a : Fin g) := hrs a (v a)
    (by
      change w a (tag (a,false)) + f (tag (a,false)) = r a
      exact (congrArg (w a (tag (a,false)) + ·) (ef (a,false))).trans (by simp [t]))
    (by
      change w a (tag (a,true)) + f (tag (a,true)) = s a
      exact (congrArg (w a (tag (a,true)) + ·) (ef (a,true))).trans (by simp [t]))
  choose z' hz' using fun a => solve_pair (c := true) (p a) (fun j => v a (p a j)) (P a)
    (fun _ => ok a)
  refine ⟨Sum.elim z (fun x => z' x.1 x.2), f, ?_⟩
  rintro (u|⟨a,_|i⟩) y
  · simpa [action,J,A,b,Fintype.sum_sum_type,Fintype.sum_prod_type] using hz u y
  · obtain ⟨j,rfl⟩ := (p a).surjective y
    simpa [action,J,A,b,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,v,w] using (hz' a j).1
  · obtain ⟨j,rfl⟩ := (p a).surjective y
    simpa [action,J,A,b,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,P] using (hz' a j).2 i

end IntegralSlices
