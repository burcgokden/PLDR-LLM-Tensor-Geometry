module
public import Proofs.LeadingPrice

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open Real Module IntegralSlices.RestrictedImage
open scoped Classical
variable [Fintype A] [Fintype B] [Fintype C]

def cut (F : Tri A B C) : Matrix A (B × C) ℝ := Matrix.of fun a v => F a v.1 v.2

lemma row_price (P : Price (1/2) (1/2) (1/2)) (F : Tri A B C)
    (hr : 0 < (cut F).rank) : log (cut F).rank ≤ P.H F := by
  let S := LinearMap.range (cut F)ᵀ.mulVecLin
  let f : B × C → S →ₗ[ℝ] ℝ := fun x => {
    toFun := fun v => v.val x
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  let keep := fun i => layer f pivotKey i ≠ ⊥
  let V := {i // keep i}
  have hc : (cut F).rank ≤ Fintype.card V := by
    have h := split_dim f pivotKey pivotKey_inj (by
      intro x hx
      exact Subtype.ext (funext fun i => hx i))
    change _ = finrank ℝ (LinearMap.range (cut F)ᵀ.mulVecLin) at h
    rw [finrank_range_mulVecLin,rank_transpose] at h
    rw [← h,show Fintype.card V = _ from Fintype.card_subtype keep]
    calc
      _ ≤ ∑ i, if keep i then 1 else 0 := by
        refine sum_le_sum fun i _ => ?_
        split
        · simpa using (layer f pivotKey i).finrank_le
        next he =>
          rw [not_ne_iff.mp (show ¬ layer f pivotKey i ≠ ⊥ from he),finrank_bot]
      _ = _ := by rw [sum_boole,Nat.cast_id]
  have : Nonempty V := Fintype.card_pos_iff.mp (hr.trans_le hc)
  have exists_row (x : V) :
      ∃ p : A → ℝ, ((cut F)ᵀ *ᵥ p) x.val ≠ 0 ∧
        ∀ j, pivotKey j < pivotKey x.val → ((cut F)ᵀ *ᵥ p) j = 0 := by
    obtain ⟨_,⟨v,hv,rfl⟩,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show layer f pivotKey x.val ≠ ⊥ from x.property)
    obtain ⟨p,hp⟩ := v.property
    refine ⟨p,?_⟩
    rw [← mulVecLin_apply,hp]
    exact ⟨hne,fun j hj => hv j hj⟩
  choose R hR hL using exists_row
  let G : Tri V B C := fun x i j => ((cut F)ᵀ *ᵥ R x) (i,j)
  have hg : P.H G ≤ P.H F := by
    refine le_trans (le_of_eq ?_) (P.local_maps F (Matrix.of R)
      (1 : Matrix B B ℝ) (1 : Matrix C C ℝ))
    congr 1;funext x i j
    simp [G,mulVec,dotProduct,cut,Matrix.one_apply,mul_ite,ite_mul,mul_comm]
  refine (log_le_log (by positivity) (Nat.cast_le.mpr hc)).trans (le_trans ?_ hg)
  exact pivot_price P G (fun x => x.val.1) (fun x => x.val.2)
    (fun _ _ h => Subtype.ext h) hR (fun x i j h => le_of_not_gt (fun he => h (hL x _ he)))

end PLGAPrice
