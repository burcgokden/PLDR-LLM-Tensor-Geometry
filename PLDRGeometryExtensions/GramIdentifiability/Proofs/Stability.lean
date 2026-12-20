module
public import Proofs.Schur
public import Proofs.Uniqueness

@[expose] public section
noncomputable section
namespace PLGAStability
open Matrix Finset Filter Topology
open PLDR
variable {I : Type} [Fintype I] [Nonempty I] {ε m : ℝ}

variable {S : Type} [Fintype S] {Q R : Matrix S I ℝ} {τ : ℝ} {γ β p q : I → ℝ}

def frob (D : I → I → ℝ) := Real.sqrt (energy D)

def Margin (ε m : ℝ) (D : I → I → ℝ) := ∀ i, m ≤ margin ε (center (D i))

lemma obs (he : 0 < ε) (hm : 0 < m) (D E : I → I → ℝ)
    (hd : Margin ε m D) (hf : Margin ε m E) :
    kappa γ ^ 2 * m ^ 3 * energy (centered (D-E)) ≤
      ε * energy (normalized ε γ β D - normalized ε γ β E) := by
  unfold energy
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have hh : centered (D-E) i = fun j => center (D i) j - center (E i) j := by
    funext j
    simp [centered,center,mean,sum_sub_distrib,sub_div];ring
  rw [hh]
  exact observed_row he hm (hd i) (hf i)

theorem sharp (he : 0 < ε) (hm : 0 < m)
    (hp : Witness (gram Q) p τ) (hq : Witness (gram R) q τ)
    (hd : Margin ε m (gram Q)) (hf : Margin ε m (gram R))
    (hk : 0 < kappa γ) (β : I → ℝ) :
    frob (gram Q - gram R) ≤
      Real.sqrt (2+4*τ^2+τ^4) * Real.sqrt ε / (kappa γ * Real.sqrt (m^3)) *
        frob (normalized ε γ β (gram Q) - normalized ε γ β (gram R)) := by
  have h := completion (gram_symm Q) (gram_symm R) hp hq
  have hh := obs (γ:=γ) (β:=β) he hm _ _ hd hf
  let C := 2+4*τ^2+τ^4
  have hc : 0 < C := by unfold C;positivity
  unfold frob
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (energy_nn _),mul_pow,div_pow,mul_pow,mul_pow,
    Real.sq_sqrt hc.le,Real.sq_sqrt he.le,Real.sq_sqrt (by positivity),Real.sq_sqrt (energy_nn _),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold C at *
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ kappa γ^2 * m^3 by positivity),
    mul_le_mul_of_nonneg_left hh hc.le]

omit [Nonempty I] in
theorem stability [Nontrivial I] {g : ℝ} (he : 0 < ε) (hm : 0 < m)
    (hp : Witness (gram Q) p τ) (hq : Witness (gram R) q τ)
    (hd : Margin ε m (gram Q)) (hf : Margin ε m (gram R))
    (hg : 0 < g) (hγ : GainFloor γ g) (β : I → ℝ) :
    frob (gram Q - gram R) ≤
      Real.sqrt (2+4*τ^2+τ^4) * Real.sqrt (Fintype.card I * ε) / (g * Real.sqrt (m^3)) *
        frob (normalized ε γ β (gram Q) - normalized ε γ β (gram R)) := by
  have hk := gain_floor hg hγ
  have hk0 : 0 < g / Real.sqrt (Fintype.card I) := by positivity
  refine le_trans (sharp he hm hp hq hd hf (hk0.trans_le hk) β) ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine le_trans (b:=Real.sqrt (2+4*τ^2+τ^4) * Real.sqrt ε /
    (g / Real.sqrt (Fintype.card I) * Real.sqrt (m^3))) (by gcongr) (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity)]
  field_simp

/-- Full row rank of QC supplies a centered Schur certificate, including the square case. -/
theorem certificate [DecidableEq I] (Q : Matrix S I ℝ)
    (hr : (Q * Wires.centering I).rank = Fintype.card S) :
    ∃ p τ, Witness (gram Q) p τ := by
  classical
  let C := Wires.centering I
  have ht : LinearMap.range (Q*C).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi,Matrix.finrank_range_mulVecLin];exact hr)
  obtain ⟨U,hU⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective (Q*C).mulVec from (LinearMap.range_eq_top.mp ht))
  let w := U.mulVec (Q.mulVec 1)
  let x := C.mulVec w
  have he : Q.mulVec x = Q.mulVec 1 := by
    unfold x w; rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  have hd : (Fintype.card I : ℝ) ≠ 0 := by positivity
  refine ⟨x,Real.sqrt (PLDR.sq x / Fintype.card I),?_,?_,?_⟩
  · have h : x = center w := by
      ext i; simp [x,C,Wires.centering,Matrix.mulVec,dotProduct,center,mean,
        sub_mul,ite_mul,sum_sub_distrib,← mul_sum,div_eq_mul_inv,mul_comm]
    rw [h,sum_center]
  · rw [Real.sq_sqrt (div_nonneg (PLDR.sq_nonneg _) (by positivity)),mul_div_cancel₀ _ hd]
  · intro i
    have hz : Q.mulVec (1-x) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
    change ((Qᵀ * Q).mulVec (1-x)) i = _
    rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero];rfl

end PLGAStability
