module
public import Proofs.System

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

variable {m : ℕ}

lemma rank_budget (F : Tensor K I I L) (hm : 2*(Fintype.card I:ℝ)+1 ≤ m * gamma F)
    (X : Matrix I I K) :
    (2*Fintype.card I+1)*X.rank ≤ m*(probe F X).rank := by
  have he := (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) X.rank))
  rw [mul_assoc] at he
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_left (probe_bound F X) (Nat.cast_nonneg m))

lemma geom_strict (n M p : ℕ) (hp : 2 ≤ p) (hm : 0 < M) (f : ℕ → ℕ)
    (h : ∀ i, f i * p^(i+1) ≤ M) : ∑ i : Fin n, f i.val < M := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  let u := (p:ℝ)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have aux : (∑ i ∈ range n, (f i:ℝ)) < M := by
    calc
      _ ≤ ∑ i ∈ range n, ((M:ℝ)*u^i - (M:ℝ)*u^(i+1)) := by
        apply sum_le_sum
        intro i _
        have he : (f i:ℝ) ≤ (M:ℝ)*u^(i+1) := by
          unfold u
          rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
          exact_mod_cast h i
        have hh : (M:ℝ)*u^i = M*u^(i+1)*p := by unfold u;rw [pow_succ];field_simp
        nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (M:ℝ)*u^(i+1) by positivity)]
      _ < _ := by
        rw [sum_range_sub' (fun i => (M:ℝ)*u^i),pow_zero,mul_one]
        exact sub_lt_self _ (by positivity)
  rw [← Fin.sum_univ_eq_sum_range] at aux
  exact_mod_cast aux

variable [Fintype K]

abbrev Stratum (K I : Type) [Field K] (r : ℕ) := {X : Matrix I I K // X.rank = r}

lemma stratum_bound (r : ℕ) : Fintype.card (Stratum K I r) ≤
    Fintype.card K ^ (2 * Fintype.card I * r) := by
  choose P Q eq using fun x : Stratum K I r => factor x.val x.property
  let f := fun x : Stratum K I r => (P x,Q x)
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((eq x).trans ((congrArg (fun z => z.1 * z.2) h).trans (eq y).symm))
  apply (Fintype.card_le_of_injective f hf).trans
  rw [Fintype.card_prod,← Fintype.card_congr Matrix.of,← Fintype.card_congr Matrix.of]
  simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]
  exact le_of_eq (by congr 1;ring)

abbrev failures (F : Tensor K I I L) (m r : ℕ) :=
  Σ x : Stratum K I r, Fin m → LinearMap.ker (probe F x.val).mulVecLin

lemma failure_bound (F : Tensor K I I L) (hm : 2*(Fintype.card I:ℝ)+1 ≤ m * gamma F)
    (r : ℕ) :
    Fintype.card (failures F m r) * Fintype.card K ^ r ≤ Fintype.card (Fin m → I × I → K) := by
  let q := Fintype.card K
  let n := Fintype.card I
  have hp : 1 < q := Fintype.one_lt_card
  rw [Fintype.card_sigma,sum_mul,Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,← pow_mul]
  by_cases hx : Nonempty (Stratum K I r)
  · have hh (x : Stratum K I r) :
        (2*n*r+r) + finrank K (LinearMap.ker (probe F x.val).mulVecLin) * m ≤ n*n*m := by
      have he := rank_budget F hm x.val
      rw [x.property] at he
      have hr := (probe F x.val).mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_prod] at hr
      unfold n
      nlinarith [congrArg (fun y => y*m) hr]
    have hle : 2*n*r ≤ n*n*m := by have hh' := hh hx.some;omega
    calc
      _ ≤ ∑ _x : Stratum K I r, q^(n*n*m-2*n*r) := by
        refine sum_le_sum fun x _ => ?_
        rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K:=K),
          ← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by omega : 0 < q) (by have hv := hh x;omega)
      _ ≤ _ := by
        rw [sum_const,card_univ,smul_eq_mul]
        exact (Nat.mul_le_mul_right _ (stratum_bound (K:=K) (I:=I) r)).trans_eq
          (by rw [← pow_add,Nat.add_sub_of_le hle])
  · have : IsEmpty (Stratum K I r) := not_nonempty_iff.mp hx
    simp

theorem finite_split (F : Tensor K I I L) (hm : 2*(Fintype.card I:ℝ)+1 ≤ m * gamma F) :
    splits F m := by
  let U := Fin m → I × I → K
  let W := Σ i : Fin (Fintype.card I), failures F m (i.val+1)
  let g : W → U := fun w t => (w.2.2 t).val
  have hcard : Fintype.card W < Fintype.card U := by
    rw [Fintype.card_sigma]
    exact geom_strict _ _ _ Fintype.one_lt_card Fintype.card_pos
      (fun i => Fintype.card (failures F m (i+1))) fun _ => failure_bound F hm _
  have hn : ¬Function.Surjective g := fun h => hcard.not_ge (Fintype.card_le_of_surjective g h)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  refine detects_split (a:=a) fun X h => ?_
  by_contra hne
  have hp := rank_pos X hne
  have hl := rank_le_card_width X
  let i : Fin (Fintype.card I) := ⟨X.rank-1,by omega⟩
  let x : Stratum K I (i.val+1) := ⟨X,by dsimp [i];omega⟩
  exact ha ⟨i,x,fun t => ⟨a t,h t⟩⟩ rfl

end BilinearRates
