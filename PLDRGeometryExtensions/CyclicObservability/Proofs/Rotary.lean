module

public import Proofs.Postprocess

/-! A fixed rotary query bias in complex coordinates supplies a maximal-rank
witness. The length bound follows on an open dense set. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires Filter Topology
open scoped Matrix.Norms.Elementwise

variable {a d : ℕ}

def leading (Q : Matrix (Fin a) (Fin d) ℝ) : Matrix (Fin d) (Fin (min a d)) ℝ :=
  Qᵀ.submatrix id (Fin.castLE (min_le_left a d))

theorem bias (Q : Matrix (Fin a) (Fin d) ℝ)
    (nodes c : Fin d → ℂ) (b : Fin d → Fin d → ℂ)
    (hin : Function.Injective nodes) (hc : ∀ j, c j ≠ 0)
    (h : ∀ i j, ∑ k, b j k * (Q i k : ℂ) = c j * nodes j ^ i.val) :
    Function.Injective (leading Q).mulVec := by
  rw [← coe_mulVecLin,← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  let u := Fin.castLE (min_le_left a d)
  let v := Fin.castLE (min_le_right a d)
  let L := nodes ∘ v
  have hi : Function.Injective L := hin.comp (fun _ _ he => Fin.ext (congrArg (Fin.val (n := d)) he))
  have eq (j : Fin d) : (∑ i, nodes j ^ i.val * (z i : ℂ)) = 0 := by
    apply mul_left_cancel₀ (hc j)
    rw [mul_zero,Finset.mul_sum]
    calc
      _ = ∑ i, ∑ k, b j k * (Q (u i) k : ℂ) * (z i : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul,h,← mul_assoc]
        rfl
      _ = ∑ k, b j k * (↑((leading Q *ᵥ z) k) : ℂ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp [mulVec,dotProduct,leading,u,Finset.mul_sum,mul_assoc]
      _ = 0 := by rw [mulVecLin_apply] at hz; simp [hz]
  have hk := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det (Matrix.vandermonde L)).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr hi)))
  have z0 : (fun i => (z i : ℂ)) = 0 := by
    apply hk
    rw [mulVec_zero]
    funext j
    simpa [mulVec,dotProduct,Matrix.vandermonde_apply,L] using eq (v j)
  funext i
  simpa using congrFun z0 i

theorem max_rank (Q : Matrix (Fin a) (Fin d) ℝ)
    (h : Function.Injective (leading Q).mulVec) : Q.rank = min a d := by
  have e := LinearMap.finrank_range_of_inj (f := (leading Q).mulVecLin) h
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi,Fintype.card_fin] at e
  have t : (leading Q).rank ≤ Qᵀ.rank := Matrix.rank_submatrix_le _ _ _
  rw [Matrix.rank_transpose,e] at t
  exact le_antisymm (le_min (by simpa using Q.rank_le_card_height)
    (by simpa using Q.rank_le_card_width)) t

theorem generic_windows {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (Q : Θ → Matrix (Fin a) (Fin d) ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => Q x i j) θ)
    (u : Θ) (nodes c : Fin d → ℂ) (b : Fin d → Fin d → ℂ)
    (hin : Function.Injective nodes) (hc : ∀ j, c j ≠ 0)
    (h : ∀ i j, ∑ k, b j k * (Q u i k : ℂ) = c j * nodes j ^ i.val) :
    ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, (Q θ).rank = min a d ∧
      ∀ (ν : ℕ), 1 ≤ ν → ∀ U : Matrix (Fin a) (Fin ν) ℝ,
        Uᵀ * U = 1 → (Q θ)ᵀ * U = 0 → d+ν ≤ a := by
  have a1 := Panel.generic_of_limit (fun x => leading (Q x)) (fun _ _ _ => ha _ _ _)
    (fun _ => u) (fun _ => 1) _ (bias (Q u) nodes c b hin hc h)
    (by simp)
  refine ⟨_,a1.1,a1.2,fun θ hθ => ?_⟩
  have e := max_rank (Q θ) hθ
  exact ⟨e,fun ν hν => window_size a d ν hν (Q θ) e⟩

end PLDR.Visible
