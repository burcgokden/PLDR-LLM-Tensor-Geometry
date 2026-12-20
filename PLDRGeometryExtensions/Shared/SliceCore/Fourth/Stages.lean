module
public import SliceCore.Fourth.Channels
/-! The first two factors produce 50 intermediate rows. The last two
map those rows to 252, leaving four more to be filled by the kernel. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Circuit
open Finset Four
abbrev Quad := II × II
abbrev Mid := I × II
abbrev M48 := Ten ⊕ (I ⊕ Fin 34)
abbrev M50 := M48 ⊕ Bool
abbrev DOne := Mid × I → I → ℤ
abbrev DTwo := Mid → I → ℤ
abbrev DThree := II → I → ℤ

def order : M50 ≃ Ten ⊕ (I ⊕ (Fin 34 ⊕ Bool)) :=
  (Equiv.sumAssoc Ten (I ⊕ Fin 34) Bool).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc I (Fin 34) Bool))

theorem relabel {J Q : Type} [Fintype J] [Fintype Q] (k : ℕ)
    (e : Fintype.card J = k*4) (h : Fintype.card Q = k*9) : Covers V J Q := by
  let f := Fintype.equivFinOfCardEq e
  let g := Fintype.equivFinOfCardEq h
  have m : Rect V 4 9 := centered_full (d:=2) (by decide)
  exact ((m.scale k).labels f).rows g.toEmbedding

def firstOutput (d : DOne) (e : DTwo) (a : Bool → ℤ) (b : I → Bool → ℤ) (u : Mid) (y : II) :=
  square d a u y + single e (b y.1) u y.2

theorem initial (d : DOne) (e : DTwo) :
    ∃ P : Port VV (Bool ⊕ Fin 8) M50 Mid,
      (∀ a b, P.Hit 0 (firstOutput d e a b)) ∧
      ∀ f, (∀ i : M48, f (.inl i) = 0) → P.Hit f 0 := by
  obtain ⟨a,ha⟩ := first d
  obtain ⟨b,hb⟩ := pair e
  obtain ⟨c,hc⟩ := plain (relabel (J:=Fin 16) (Q:=Fin 34 ⊕ Bool) 4
    (by simp) (by simp)) Mid
  obtain ⟨s,hs⟩ := plain (relabel (J:=Fin 8) (Q:=Bool ⊕ Fin 16) 2
    (by simp) (by simp)) (Mid × I)
  refine ⟨(a.add (s.join (b.add c))).index order,?_,?_⟩
  · intro z t
    apply Port.rename order
    have hx : (s.join (b.add c)).Hit 0 (fun u y => single e (t y.1) u y.2) :=
      Port.pass hs _ _ (fun y => Port.left c (hb (t y)))
    exact Port.split (f:=0) (ha z) hx
  intro f hf
  apply Port.rename order
  have h1 : a.Hit (fun q => f (order.symm (.inl q))) 0 := by
    have eq : (fun q => f (order.symm (.inl q))) = 0 :=
      funext fun q => hf (.inl q)
    rw [eq]
    exact a.origin
  have h2 : (s.join (b.add c)).Hit (fun q => f (order.symm (.inr q))) 0 := by
    apply Port.pass hs
    intro y
    have e : b.Hit (fun q v => f (order.symm (.inr (.inl q))) (y,v)) 0 := by
      have eq : (fun q v => f (order.symm (.inr (.inl q))) (y,v)) = 0 :=
        funext fun q => funext fun v => congrFun (hf (.inr (.inl q))) (y,v)
      rw [eq]
      exact b.origin
    have H := Port.split (A:=b) (B:=c) (f:=fun q v => f (order.symm (.inr q)) (y,v)) e (hc _)
    rw [zero_add] at H
    exact H
  simpa using Port.split (f:=fun q => f (order.symm q)) h1 h2

def lastOutput (D : DThree) (a : O → Bool → ℤ) :=
  contracted V (fun p => single D (a p))

theorem finalPort (D : DThree) :
    ∃ B : Port VV M50 (Fin 252) I, ∀ a,
      ∃ z, (∀ r v, action VV B.main z r v = 0) ∧
        (∀ u v, action VV B.side z u v = lastOutput D a u v) ∧
        ∀ i : M48, z (.inl i) = 0 := by
  obtain ⟨b,hb⟩ := pair D
  obtain ⟨s,_⟩ := plain (relabel (J:=M48) (Q:=Fin 108) 12
    (by simp [M48,Ten,I,Index]) (by simp)) II
  obtain ⟨u,_⟩ := plain (relabel (J:=Fin 108 ⊕ I) (Q:=Fin 252) 28
    (by simp [I,Index]) (by simp)) I
  refine ⟨(s.add b).join u,fun a => ?_⟩
  choose z hz he using fun p => hb (a p)
  let x (p : O) := Sum.elim (0 : M48 → O → ℤ) (z p)
  have h (p : O) (r : Fin 108 ⊕ I) (v : I) : action V (s.add b).main (x p) r v = 0 := by
    cases r with
    | inl => simp [action,x,Port.add,combine,Fintype.sum_sum_type]
    | inr r => simpa [action,x,Port.add,combine,Fintype.sum_sum_type] using hz p r v
  let y : M50 → OO → ℤ := fun j o => x o.2 j o.1
  have hy (r : Fin 252) (t : II) : action VV ((s.add b).join u).main y r t = 0 := by
    have hh := relay V V (s.add b).main u.main x 0 (fun p r v => h p r v) r t.1 t.2
    exact hh.trans (by simp [action])
  refine ⟨y,hy,?_,fun _ => rfl⟩
  intro r t
  let F := fun i j (_ : Unit) => (s.add b).side j (r,i)
  have H := bonus_join V V F x t.1 t.2
  have g := relay V V (s.add b).main u.side x 0 (fun p r v => h p r v) r t.1 t.2
  have gr : action VV (mix (s.add b).main u.side) y r t = 0 :=
    g.trans (by simp [action])
  have side : bonus V V F x t.1 t.2 = lastOutput D a r t := by
    unfold bonus lastOutput contracted
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro p _
    dsimp only
    rw [← he]
    simp [F,x,Port.add,action,Fintype.sum_sum_type]
  rw [← side,← H]
  have eq : action VV ((s.add b).join u).side y r t =
      action VV (fun j _ a => F a.2 j () a.1) y () t +
      action VV (mix (s.add b).main u.side) y r t := by
    simp only [action,Port.join,F,add_mul,sum_add_distrib]
  exact eq.trans ((congrArg (_ + ·) gr).trans (add_zero _))

def four (X : Type) : (X × X) × (X × X) ≃ (Fin 4 → X) where
  toFun t := ![t.1.1,t.1.2,t.2.1,t.2.2]
  invFun f := ((f 0,f 1),(f 2,f 3))
  left_inv _ := rfl
  right_inv f := by funext i;fin_cases i <;> rfl

abbrev First := OO → Bool → ℤ
abbrev Second := OO → I → Bool → ℤ
abbrev Third := II → O → Bool → ℤ

def residual (d : DOne) (e : DTwo) (k : DThree) (a : First) (b : Second) (c : Third)
    (u : I) (t : Quad) :=
  contracted VV (fun p => firstOutput d e (a p) (b p)) u t + lastOutput k (c t.1) u t.2

theorem complete (d : DOne) (e : DTwo) (k : DThree)
    (h : ∀ f : I → Quad → ℤ, ∃ a b c, residual d e k a b c = f) :
    Realizes 2 true 4 10 := by
  obtain ⟨P,early,hh⟩ := initial d e
  obtain ⟨B,late⟩ := finalPort k
  have fill (g : I → Quad → ℤ) : (P.join B).Hit 0 g := by
    obtain ⟨a,b,c,rfl⟩ := h g
    choose z hz he zero using fun y => late (c y)
    have w := Port.link (A:=P) (B:=B) z (fun p => firstOutput d e (a p) (b p))
    have pre (p : OO) : P.Hit (fun q y => z y q p) (firstOutput d e (a p) (b p)) := by
      obtain ⟨x,hx,dx⟩ := hh (fun q y => z y q p)
        (fun i => funext fun y => congrFun (zero y i) p)
      obtain ⟨y,hy,dy⟩ := early (a p) (b p)
      have lin {Y : Type} (A : Bool ⊕ Fin 8 → Y → II → ℤ) (q : Y) (v : II) :
          action VV A (x+y) q v = action VV A x q v + action VV A y q v := by
        simp only [action,Pi.add_apply,mul_add,sum_add_distrib]
      exact ⟨x+y,fun q v => by rw [lin,hx,hy];simp,fun u v => by rw [lin,dx,dy];simp⟩
    have result := w pre 0 hz
    simp only [he] at result
    exact result
  have r : Rect (joined VV VV) 10 256 := ((P.join B).finish fill).rect
    (by simp) (by simp [I,Index])
  apply Rect.realize (q:=256) _ (by decide)
  apply Covers.relabel r (four O) (four I)
  intro b x y
  simp [words,joined,VV,V,four,Fin.prod_univ_succ,mul_assoc]
  rfl


end IntegralSlices.Circuit
