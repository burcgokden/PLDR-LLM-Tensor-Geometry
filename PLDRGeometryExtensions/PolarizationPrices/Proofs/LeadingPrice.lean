module
public import Proofs.PairEntropy

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open Real
open scoped Classical
variable [Fintype E] [Fintype B] [Fintype C] {n : ℕ}

def pivotKey (v : B × C) : ℕ :=
  (Fintype.equivFin B v.1).val * Fintype.card C + (Fintype.equivFin C v.2).val

lemma pivotKey_inj : Function.Injective (@pivotKey B C _ _) := by
  intro x y h
  let a := Fintype.equivFin B
  let b := Fintype.equivFin C
  have hx := (b x.2).isLt
  have hy := (b y.2).isLt
  change (a x.1).val * Fintype.card C + (b x.2).val =
    (a y.1).val * Fintype.card C + (b y.2).val at h
  have he : (a x.1).val = (a y.1).val := by
    rcases lt_trichotomy (a x.1).val (a y.1).val with e|e|e
    · nlinarith [Nat.mul_le_mul_right (Fintype.card C) (Nat.succ_le_of_lt e)]
    · exact e
    · nlinarith [Nat.mul_le_mul_right (Fintype.card C) (Nat.succ_le_of_lt e)]
  rw [he] at h
  exact Prod.ext (a.injective (Fin.ext he)) (b.injective (Fin.ext (Nat.add_left_cancel h)))

omit [Fintype E] in
def projectOrbit (u : Seq E n) (y : E → B) (x : Orbit u) : Orbit (y ∘ u) :=
  ⟨y ∘ x.val,by
    obtain ⟨σ,hσ⟩ := transport x.property
    rw [hσ];exact hist_move (y ∘ u) σ⟩

omit [Fintype E] in
lemma orbit_sum (u : Seq E n) (f : E → ℕ) (x : Orbit u) :
    ∑ i, f (x.val i) = ∑ i, f (u i) := by
  obtain ⟨σ,hσ⟩ := transport x.property
  rw [hσ];exact Equiv.sum_comp σ (f ∘ u)

omit [Fintype E] in
lemma pivot_support (F : Tri E B C) (y : E → B) (z : E → C)
    (he : ∀ e, F e (y e) (z e) ≠ 0)
    (hl : ∀ e i j, F e i j ≠ 0 → pivotKey (y e,z e) ≤ pivotKey (i,j))
    (u : Seq E n) :
    support (fun (x : Orbit u) (v : Orbit (y ∘ u)) (w : Orbit (z ∘ u)) =>
      power F n x.val v.val w.val) id (projectOrbit u y) (projectOrbit u z) := by
  intro x v w
  simp only [power,prod_ne_zero_iff]
  constructor
  · intro h
    have heq : ∑ i, pivotKey (y (x.val i),z (x.val i)) = ∑ i, pivotKey (v.val i,w.val i) := by
      let f (b : B) := (Fintype.equivFin B b).val * Fintype.card C
      let g (c : C) := (Fintype.equivFin C c).val
      unfold pivotKey
      rw [sum_add_distrib,sum_add_distrib]
      exact congrArg₂ (·+·) ((orbit_sum u (f ∘ y) x).trans (orbit_sum _ f v).symm)
        ((orbit_sum u (g ∘ z) x).trans (orbit_sum _ g w).symm)
    have eq (i : Fin n) : (y (x.val i),z (x.val i)) = (v.val i,w.val i) :=
      pivotKey_inj ((sum_eq_sum_iff_of_le (fun i hi => hl _ _ _ (h i hi))).mp heq i (mem_univ i))
    exact ⟨x,rfl,Subtype.ext (funext fun i => congrArg Prod.fst (eq i)),
      Subtype.ext (funext fun i => congrArg Prod.snd (eq i))⟩
  · rintro ⟨r,rfl,rfl,rfl⟩ i _
    exact he (r.val i)

lemma pivot_price [Nonempty E] (P : Price (1/2) (1/2) (1/2)) (F : Tri E B C)
    (y : E → B) (z : E → C) (hinj : Function.Injective fun e => (y e,z e))
    (he : ∀ e, F e (y e) (z e) ≠ 0)
    (hl : ∀ e i j, F e i j ≠ 0 → pivotKey (y e,z e) ≤ pivotKey (i,j)) :
    log (Fintype.card E) ≤ P.H F := by
  apply drop_log (K:=(Fintype.card E:ℝ)) (by positivity)
  intro n
  have ho := orbit_cost (flat_law (E:=E)) id n
  rw [self_entropy] at ho
  apply ho.trans
  have hw := (flat_law (E:=E)).prod n
  calc
    _ ≤ ∑ u, product (flatLaw E) n u * (n * P.H F + Fintype.card E * log (n+1:ℕ)) := by
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (hw.1 u)
      have : Nonempty (Orbit u) := ⟨⟨u,rfl⟩⟩
      have hi : Function.Injective fun x => (projectOrbit u y x, projectOrbit u z x) := by
        intro a b h
        apply Subtype.ext;funext i;apply hinj
        exact Prod.ext (congrArg (fun q => q.1.val i) h) (congrArg (fun q => q.2.val i) h)
      have hb := pair_bound P _ _ (pivot_support F y z he hl u) hi
      rw [← P.power_law]
      exact hb.trans (P.select (power F n) (fun x : Orbit u => x.val)
        (fun x : Orbit (y ∘ u) => x.val) (fun x : Orbit (z ∘ u) => x.val))
    _ = _ := by rw [← sum_mul,hw.2,one_mul]

end PLGAPrice
