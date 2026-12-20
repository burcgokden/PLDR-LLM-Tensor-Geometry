module
public import Proofs.Prices

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open scoped Classical
open Real
variable {x : E → A} {y : E → B} {z : E → C} {F : Tri A B C} {a b c : ℝ}

def first (x : E → A) (p : E × A × B × C) := (x p.1,p.2.2.2,p.2.2.1)
def second (y : E → B) (p : E × A × B × C) := (y p.1,p.2.2.2,p.2.1)
def third (z : E → C) (p : E × A × B × C) := (z p.1,p.2.2.1,p.2.1)

lemma support.balance (h : support F x y z) : support (wires F A B C)
    (first (B:=B) (C:=C) x) (second y) (third z) := by
  rintro ⟨i,k',j'⟩ ⟨j,k'',i'⟩ ⟨k,j'',i''⟩
  simp only [wires,first,second,third,Prod.mk.injEq,Prod.exists]
  split
  · rename_i he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simpa using h i j k
  · rename_i he
    simp;grind

variable [Fintype A] [Fintype B] [Fintype C]

def code (A : Type) [Fintype A] (i : A) : ℤ := ((Fintype.equivFin A i).val : ℤ)

lemma code_inj (A : Type) [Fintype A] : Function.Injective (code A) := by
  intro i j e
  exact (Fintype.equivFin A).injective (Fin.ext (Int.ofNat_injective e))

lemma Tight.balance (h : Tight x y z) :
    Tight (first (B:=B) (C:=C) x) (second y) (third z) := by
  obtain ⟨I,_,α,β,hi,hc⟩ := h
  let f (p : A × C × B) : I ⊕ Fin 3 → ℤ :=
    Sum.elim (α p.1) ![code C p.2.1,code B p.2.2,0]
  let g (p : B × C × A) : I ⊕ Fin 3 → ℤ :=
    Sum.elim (β p.1) ![-code C p.2.1,0,code A p.2.2]
  refine ⟨I ⊕ Fin 3,inferInstance,f,g,?_,?_⟩
  · rintro ⟨e,i,j,k⟩ ⟨e',i',j',k'⟩ h1 h2
    have he : e=e' := hi _ _ (funext fun u => congrFun h1 (.inl u))
      (funext fun u => congrFun h2 (.inl u))
    have ha : i=i' := code_inj A (congrFun h2 (.inr 2))
    have hb : j=j' := code_inj B (congrFun h1 (.inr 1))
    have hk : k=k' := code_inj C (congrFun h1 (.inr 0))
    simp [he,ha,hb,hk]
  · rintro ⟨e,i,j,k⟩ ⟨e',i',j',k'⟩ he
    simp only [third,Prod.mk.injEq] at he
    obtain ⟨hz,rfl,rfl⟩ := he
    ext (r|r)
    · exact congrFun (hc _ _ hz) r
    · fin_cases r <;> simp [f,g,first,second]

variable [Fintype E]

def regular (x : E → A) := ∀ i, degree x i * Fintype.card A = Fintype.card E

omit [Fintype A] in
lemma by_sum (x : E → A) (a : A) : degree x a = ∑ e, if x e = a then 1 else 0 := by
  simp [degree]

lemma first_degree (hx : regular x) (p : A × C × B) :
    degree (first (B:=B) (C:=C) x) p = Fintype.card E := by
  obtain ⟨i,j,k⟩ := p
  rw [by_sum,← hx i,by_sum,sum_mul]
  simp [first,Fintype.sum_prod_type,ite_and,ite_mul]

lemma second_degree (hy : regular y) (p : B × C × A) :
    degree (second (A:=A) (C:=C) y) p = Fintype.card E := by
  obtain ⟨i,j,k⟩ := p
  rw [by_sum,← hy i,by_sum,sum_mul]
  simp [second,Fintype.sum_prod_type,ite_and,ite_mul,apply_ite Finset.card]

lemma third_degree (hz : regular z) (p : C × B × A) :
    degree (third (A:=A) (B:=B) z) p = Fintype.card E := by
  obtain ⟨i,j,k⟩ := p
  rw [by_sum,← hz i,by_sum,sum_mul]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  by_cases h : z e = i
  · simp only [third,Fintype.sum_prod_type,h,Prod.mk.injEq,true_and,ite_true,one_mul]
    rw [sum_eq_single k]
    · rw [sum_eq_single j]
      · simp
      · intro j' _ hj; simp [hj]
      · simp
    · intro k' _ hk;simp [hk]
    · simp
  · simp [third,h]

theorem regular_price [Nonempty E] (P : Price a b c) (h : support F x y z) (ht : Tight x y z)
    (hx : regular x) (hy : regular y) (hz : regular z) :
    a * log (Fintype.card A) + b * log (Fintype.card B) + c * log (Fintype.card C) ≤ P.H F := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have _ : Nonempty A := ⟨x e⟩
  have _ : Nonempty B := ⟨y e⟩
  have _ : Nonempty C := ⟨z e⟩
  have hl := degree_price P h.balance ht.balance (Fintype.card_pos (α:=E))
    (fun i => (first_degree hx i).le) (fun j => (second_degree hy j).le)
    (fun k => (third_degree hz k).le)
  rw [P.attach _ ⟨x e,y e,z e,(h _ _ _).mpr ⟨_,rfl,rfl,rfl⟩⟩] at hl
  simp only [Fintype.card_prod,Nat.cast_mul] at hl
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hl
  linarith

end PLGAPrice
