module
public import Proofs.PolarPrice

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open Real
open scoped Classical
variable [Fintype E] [Fintype B] [Fintype C]

def flatLaw (E : Type) [Fintype E] (_e : E) : ℝ := 1 / Fintype.card E

lemma flat_law [Nonempty E] : law (flatLaw E) := by
  have hp : 0 < (Fintype.card E:ℝ) := by positivity
  refine ⟨fun _ => by unfold flatLaw;positivity,?_⟩
  simp [flatLaw,hp.ne']

lemma self_entropy [Nonempty E] :
    entropy (marginal (flatLaw E) id) = log (Fintype.card E) := by
  have he : marginal (flatLaw E) id = flatLaw E := by funext i; simp [marginal]
  rw [he]
  have h (i : E) : -log (flatLaw E i) = log (Fintype.card E) := by
    rw [flatLaw,one_div,log_inv,neg_neg]
  unfold entropy
  simp_rw [h]
  rw [← sum_mul,flat_law.2,one_mul]

lemma pair_entropy [Nonempty E] (y : E → B) (z : E → C)
    (h : Function.Injective fun e => (y e,z e)) :
    entropy (marginal (flatLaw E) id) ≤
    entropy (marginal (flatLaw E) y) + entropy (marginal (flatLaw E) z) := by
  let p := flatLaw E
  have hp : law p := flat_law
  let r := marginal p y
  let s := marginal p z
  have pos {I : Type} (f : E → I) (e : E) : 0 < marginal p f (f e) := by
    apply lt_of_lt_of_le (show 0 < if f e=f e then p e else 0 by simp [p,flatLaw]; positivity)
    exact single_le_sum (f:=fun i => if f i=f e then p i else 0)
      (fun i _ => by split; exact hp.1 i;exact le_rfl) (mem_univ _)
  have hq : ∑ e, r (y e) * s (z e) ≤ 1 := by
    let g (t : B × C) := r t.1 * s t.2
    let f := fun e => (y e,z e)
    calc
      _ = ∑ t ∈ univ.image f, g t := (sum_image (f:=g) (s:=univ) h.injOn).symm
      _ ≤ ∑ t, g t := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ =>
        mul_nonneg ((hp.proj y).1 t.1) ((hp.proj z).1 t.2)
      _ = 1 := by simp only [Fintype.sum_prod_type,g,← mul_sum,s,(hp.proj z).2,mul_one,r,(hp.proj y).2]
  have he := entropy_major hp (fun i => mul_pos (pos y i) (pos z i)) hq
  rw [show marginal (flatLaw E) id = p from by funext i; simp [marginal,p]]
  apply he.trans
  unfold entropy
  rw [expect,expect,← sum_add_distrib]
  apply le_of_eq
  exact sum_congr rfl fun e _ => by
    rw [log_mul (pos y e).ne' (pos z e).ne',neg_add,mul_add]

def coord {I : Type} [Fintype I] (i : I) : ℤ := ((Fintype.equivFin I) i).val

lemma coord_inj {I : Type} [Fintype I] : Function.Injective (@coord I _) :=
  fun _ _ h => (Fintype.equivFin I).injective (Fin.ext (Int.ofNat_inj.mp h))

omit [Fintype E] in
lemma chart_tight (y : E → B) (z : E → C)
    (h : Function.Injective fun e => (y e,z e)) : Tight id y z := by
  refine ⟨Bool,inferInstance,(fun e k => if k then coord (z e) else -coord (y e)),
    (fun i k => if k then 0 else coord i),?_,?_⟩
  · intro i j ha hb
    apply h
    exact Prod.ext (coord_inj (congrFun hb false)) (coord_inj (congrFun ha true))
  · intro i j hz
    funext k;cases k <;> simp [hz]

lemma pair_bound [Nonempty E] (P : Price (1/2) (1/2) (1/2))
    {F : Tri E B C} (y : E → B) (z : E → C) (hs : support F id y z)
    (h : Function.Injective fun e => (y e,z e)) :
    log (Fintype.card E) ≤ P.H F := by
  have he := tight_price P hs (chart_tight y z h) flat_law
  have hp := pair_entropy y z h
  rw [self_entropy] at he hp
  linarith

end PLGAPrice
