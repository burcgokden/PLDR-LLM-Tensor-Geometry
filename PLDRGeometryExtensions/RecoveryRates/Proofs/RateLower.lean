module
public import Proofs.RatesPower

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

lemma preimage_dim (U : Submodule K (B → K)) (Q : Matrix B B K) :
    finrank K U ≤ finrank K (U.comap Q.mulVecLin) := by
  let f := U.mkQ.comp Q.mulVecLin
  have hr := f.finrank_range_add_finrank_ker
  have hq := U.finrank_quotient_add_finrank
  have hh := (LinearMap.range f).finrank_le
  have he : LinearMap.ker f = U.comap Q.mulVecLin := by
    unfold f;rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  rw [he] at hr
  omega

theorem recovery_bound [Nonempty B] {F : Tensor K A B L} {G : Tensor K A B J} {m : ℕ}
    (h : recovers F G m) : gamma G ≤ m * gamma F := by
  obtain ⟨P,Q,R,h⟩ := h
  obtain ⟨U,hu,e⟩ := gamma_mem F
  let V := outputs F U
  let W := U.comap Q.mulVecLin
  let f : (Fin m → V) →ₗ[K] (J → K) :=
    { toFun := fun y => ∑ i, R i *ᵥ (y i).val
      map_add' := by intros; simp [mulVec_add,sum_add_distrib]
      map_smul' := by intros; simp [Matrix.mulVec_smul,Finset.smul_sum] }
  have ht : outputs G W ≤ LinearMap.range f := by
    apply out_le
    intro x y hy
    have hqy : Q *ᵥ y ∈ U := hy
    let z (t : Fin m) : V := ⟨(∑ a, P t a x • F a) *ᵥ (Q *ᵥ y),by
      rw [sum_mulVec]
      refine V.sum_mem fun a _ => ?_
      rw [smul_mulVec]
      exact V.smul_mem _ (out_mem F a hqy)⟩
    refine ⟨z,?_⟩
    rw [← h,sum_mulVec]
    change ∑ t, R t *ᵥ (z t).val = _
    apply sum_congr rfl
    intro t _
    dsimp only [z]
    rw [← mulVec_mulVec,← mulVec_mulVec]
  have hr := (Submodule.finrank_mono ht).trans f.finrank_range_le
  simp only [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hr
  have hv := (expands G W).trans (Nat.cast_le.mpr hr)
  rw [Nat.cast_mul] at hv
  rw [e,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (preimage_dim U Q)) (gamma_nonneg G)).trans hv

theorem power_lower [Nonempty I] [Nonempty T] {F : Tensor K I I L} {n m : ℕ}
    (h : feasible F T n m) :
    (Fintype.card I:ℝ)^n ≤ m * gamma F ^ n := by
  have hh := recovery_bound h
  rw [gamma_tokens,gamma_tokens,gamma_outer,gamma_power,mul_left_comm (m:ℝ)] at hh
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem zero_impossible [Nonempty I] [Nonempty T] {F : Tensor K I I L} (hg : gamma F = 0)
    {n : ℕ} (hn : 0 < n) (m : ℕ) : ¬ feasible F T n m := by
  intro h
  have he := power_lower h
  rw [hg,zero_pow hn.ne',mul_zero] at he
  exact (not_lt.mpr he) (by positivity)

end BilinearRates
