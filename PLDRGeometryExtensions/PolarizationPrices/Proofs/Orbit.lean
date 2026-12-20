module
public import Proofs.Balance

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open scoped Classical
open Real
variable {n : ℕ}

abbrev Seq (A : Type) (n : ℕ) := Fin n → A

def hist (u : Seq A n) (i : A) : Fin (n+1) :=
  ⟨Fintype.card {j // u j = i}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans (Fintype.card_fin _).le)⟩

abbrev Orbit (u : Seq A n) := {v : Seq A n // hist v = hist u}

def move (A : Type) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Seq A n) where
  toFun u := u ∘ σ
  invFun u := u ∘ σ.symm
  left_inv u := by ext; simp
  right_inv u := by ext; simp

lemma hist_move (u : Seq A n) (σ : Equiv.Perm (Fin n)) : hist (u ∘ σ) = hist u := by
  ext i
  exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p:=fun j => u j = i) σ)

lemma transport {u v : Seq A n} (h : hist u = hist v) :
    ∃ σ : Equiv.Perm (Fin n), u = v ∘ σ := by
  let e (i : A) : {j // u j = i} ≃ {j // v j = i} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun h i))
  refine ⟨(Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv v)),?_⟩
  funext i
  exact (e (u i) ⟨i,rfl⟩).property.symm

variable {x : E → A} {y : E → B} {z : E → C} {F : Tri A B C}

def key (x : E → A) (y : E → B) (z : E → C) (u : Seq E n) :=
  (hist (copies x n u),hist (copies y n u),hist (copies z n u))

abbrev Edges (x : E → A) (y : E → B) (z : E → C) (u : Seq E n) :=
  {v : Seq E n // key x y z v = key x y z u}

def shuffle (x : E → A) (y : E → B) (z : E → C) (u : Seq E n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Edges x y z u) :=
  Equiv.subtypeEquiv (move E σ) (fun v => by
    have h (G : Type) (w : E → G) : hist (copies w n (move E σ v)) = hist (copies w n v) :=
      hist_move (copies w n v) σ
    simp only [key,h])

def ax (x : E → A) (y : E → B) (z : E → C) (u : Seq E n) :
    Edges x y z u → Orbit (copies x n u) :=
  fun v => ⟨copies x n v.val,congrArg Prod.fst v.property⟩
def ay (x : E → A) (y : E → B) (z : E → C) (u : Seq E n) :
    Edges x y z u → Orbit (copies y n u) :=
  fun v => ⟨copies y n v.val,congrArg (fun w => w.2.1) v.property⟩
def az (x : E → A) (y : E → B) (z : E → C) (u : Seq E n) :
    Edges x y z u → Orbit (copies z n u) :=
  fun v => ⟨copies z n v.val,congrArg (fun w => w.2.2) v.property⟩

lemma Tight.orbit (h : Tight x y z) (u : Seq E n) :
    Tight (ax x y z u) (ay x y z u) (az x y z u) := by
  obtain ⟨I,_,a,b,hi,hc⟩ := h
  refine ⟨Fin n × I,inferInstance,fun v k => a (v.val k.1) k.2,
    fun v k => b (v.val k.1) k.2,?_,?_⟩
  · intro i j h1 h2
    exact Subtype.ext (funext fun k => hi _ _ (funext fun l => congrFun h1 (k,l))
      (funext fun l => congrFun h2 (k,l)))
  · intro i j h3
    exact funext fun k => congrFun (hc (i.val k.1) (j.val k.1)
      (congrFun (congrArg Subtype.val h3) k.1)) k.2

lemma support.orbit (h : support F x y z) (u : Seq E n) :
    support (fun i j k => power F n i.val j.val k.val)
      (ax x y z u) (ay x y z u) (az x y z u) := by
  intro i j k
  rw [h.powered n]
  constructor
  · rintro ⟨w,hx,hy,hz⟩
    have he : key x y z w = key x y z u := by
      rw [key,key,hx,hy,hz,i.property,j.property,k.property]
    exact ⟨⟨w,he⟩,Subtype.ext hx,Subtype.ext hy,Subtype.ext hz⟩
  · rintro ⟨v,rfl,rfl,rfl⟩
    exact ⟨v.val,rfl,rfl,rfl⟩

lemma regular_of_perm [Fintype E] [Fintype A] {u : Seq A n}
    (f : E → Orbit u) (g : Equiv.Perm (Fin n) → Equiv.Perm E)
    (he : ∀ σ i, (f (g σ i)).val = (f i).val ∘ σ) : regular f := by
  have hd (i j : Orbit u) : degree f i = degree f j := by
    obtain ⟨σ,hσ⟩ := transport (j.property.trans i.property.symm)
    rw [by_sum,by_sum]
    refine Fintype.sum_equiv (g σ) _ _ ?_
    intro r
    have hiff : f (g σ r) = j ↔ f r = i := by
      rw [Subtype.ext_iff,he,hσ,Subtype.ext_iff]
      exact (move A σ).injective.eq_iff
    simp [hiff]
  intro i
  have e : (∑ j, degree f j) = Fintype.card E := by
    have h := sum_fiberwise univ f (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one,card_univ] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro j _
    unfold degree
    congr 1;ext;simp
  simp_rw [← hd i] at e
  simpa [mul_comm] using e

theorem orbit_price [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    {a b c : ℝ} (P : Price a b c) (h : support F x y z) (ht : Tight x y z) (u : Seq E n) :
    a * log (Fintype.card (Orbit (copies x n u))) + b * log (Fintype.card (Orbit (copies y n u))) +
    c * log (Fintype.card (Orbit (copies z n u))) ≤ n * P.H F := by
  have _ : Nonempty (Edges x y z u) := ⟨⟨u,rfl⟩⟩
  rw [← P.power_law]
  refine le_trans (regular_price P (h.orbit u) (ht.orbit u) ?_ ?_ ?_)
    (P.select (power F n) _ _ _)
  all_goals exact regular_of_perm _ (shuffle x y z u) (fun _ _ => rfl)

end PLGAPrice
