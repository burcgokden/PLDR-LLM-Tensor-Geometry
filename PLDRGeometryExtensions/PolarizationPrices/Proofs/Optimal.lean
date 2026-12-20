module
public import Proofs.UniformLaw

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}
open Real IntegralSlices
open scoped Classical
variable {d : ℕ} {c : Bool}

lemma width_large (d : ℕ) : 1 < width d := by unfold width; linarith [(Nat.cast_nonneg (α:=ℝ) d)]

lemma width_sq (d : ℕ) : 0 < width d^2-1 := by nlinarith [width_large d]

lemma endpoint_marginals (d : ℕ) :
    marginal (optimalLaw d) fst = endpoint d ∧ marginal (optimalLaw d) snd = endpoint d := by
  have hw := width_large d
  have hw' := width_sq d
  have he (i : Index d) : (∑ j, joint d true (1/((width d)^2-1))
      (1/(width d*(width d+1))) i j) = endpoint d i := by
    unfold endpoint
    by_cases hi : i=0
    · rw [hi,row_zero,ite_eq_left rfl,ite_eq_left rfl,show (d:ℝ)+1+0 = width d-1 by unfold width;ring]
      field_simp;ring
    · rw [row_pos _ _ _ _ hi,ite_eq_right hi]
      change 1/((width d)^2-1)+width d*(1/(width d*(width d+1))) = _
      field_simp;ring
  exact ⟨funext fun i => (marginals _ _ _ _ i).1.trans (he i),
    funext fun i => (marginals _ _ _ _ i).2.trans (he i)⟩

lemma optimal_law (d : ℕ) : law (optimalLaw d) := by
  have hw := width_large d
  have hw' := width_sq d
  refine ⟨orient_pos (by positivity) (by positivity),?_⟩
  rw [← transfer _ fst,(endpoint_marginals d).1]
  have he (i : Index d) : endpoint d i = width d / (width d^2-1) +
      if i=0 then 1/(width d+1)-width d/(width d^2-1) else 0 := by
    by_cases h : i=0 <;> simp [endpoint,h]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true,
    show (Fintype.card (Index d):ℝ) = width d from by simp [Index,width]]
  field_simp;ring

lemma no_loop (e : Edge d true) : ¬ (fst e = 0 ∧ snd e = 0) := by
  intro h
  exact e.property ⟨rfl,Sym2.eq_iff.mpr (.inl h)⟩

lemma incident_mass (d : ℕ) :
    ∑ e, (if fst e=0 ∨ snd e=0 then optimalLaw d e else 0) = 2/(width d+1) := by
  have eq (e : Edge d true) :
      (if fst e=0 ∨ snd e=0 then optimalLaw d e else 0) =
      (if fst e = 0 then optimalLaw d e else 0) + (if snd e = 0 then optimalLaw d e else 0) := by
    have h := no_loop e
    by_cases h1 : fst e = 0 <;> by_cases h2 : snd e=0 <;> simp [h1,h2] at *
  simp_rw [eq,sum_add_distrib]
  have hm (f : Edge d true → Index d) :
      (∑ e, if f e = 0 then optimalLaw d e else 0) = marginal (optimalLaw d) f 0 :=
    sum_congr rfl fun i _ => by by_cases h : f i = 0 <;> simp [h]
  rw [hm,hm,(endpoint_marginals d).1,(endpoint_marginals d).2,endpoint,ite_eq_left rfl]
  ring

lemma endpoint_pos (i : Index d) : 0 < endpoint d i := by
  have hw := width_large d
  have hw' := width_sq d
  unfold endpoint
  split <;> positivity

lemma slot_pos (i : Slot d true) : 0 < marginal (optimalLaw d) pair i := by
  obtain ⟨e,rfl⟩ := onto_pair i
  rw [optimalLaw,pair_mass]
  have hw := width_large d
  have hw' := width_sq d
  split <;> positivity

lemma constant_product (e : Edge d true) :
    endpoint d (fst e)*endpoint d (snd e)*marginal (optimalLaw d) pair (pair e) =
    ((width d+1)/(2*width d))⁻¹ / (width d^2-1)^2 := by
  have hw := width_large d
  have hw' := width_sq d
  rw [optimalLaw,pair_mass]
  have h := no_loop e
  by_cases h1 : fst e = 0 <;> by_cases h2 : snd e=0 <;>
    simp [h1,h2,endpoint] at h ⊢ <;> field_simp

lemma cross_entropy {p : Edge d true → ℝ} (hp : law p) :
    (∑ i, marginal p fst i * (-log (endpoint d i))) +
    (∑ i, marginal p snd i * (-log (endpoint d i))) +
    (∑ i, marginal p pair i * (-log (marginal (optimalLaw d) pair i))) = 2*bestValue d := by
  rw [expect,expect,expect,← sum_add_distrib,← sum_add_distrib]
  have hw := width_large d
  have hw' := width_sq d
  calc
    _ = ∑ e, p e * (2*bestValue d) := by
      refine sum_congr rfl fun e _ => ?_
      rw [← mul_add,← mul_add]
      congr 1
      have a := endpoint_pos (fst e)
      have b := endpoint_pos (snd e)
      have c := slot_pos (pair e)
      rw [← neg_add,← neg_add,← log_mul a.ne' b.ne',← log_mul (mul_pos a b).ne' c.ne',
        constant_product,log_div (by positivity) (by positivity),log_inv,log_pow,bestValue]
      push_cast
      ring
    _ = _ := by rw [← sum_mul,hp.2,one_mul]

/-- The supporting entropy inequality is exact at the displayed law, with
no symmetry, exchangeability or full-support condition on competitors. -/
theorem centered_optimum (d : ℕ) :
    law (optimalLaw d) ∧
    (∑ e, (if fst e=0 ∨ snd e=0 then optimalLaw d e else 0)) = 2/(width d+1) ∧
    objective (optimalLaw d) = bestValue d ∧
    ∀ p : Edge d true → ℝ, law p → objective p ≤ bestValue d := by
  refine ⟨optimal_law d,incident_mass d,?_,?_⟩
  · have h := cross_entropy (optimal_law d)
    rw [(endpoint_marginals d).1,(endpoint_marginals d).2] at h
    rw [objective,(endpoint_marginals d).1,(endpoint_marginals d).2]
    unfold entropy
    linarith
  · intro p hp
    have h := cross_entropy hp
    have he := ((optimal_law d).proj fst).2
    rw [(endpoint_marginals d).1] at he
    have ha := entropy_major (hp.proj fst) endpoint_pos he.le
    have hb := entropy_major (hp.proj snd) endpoint_pos he.le
    have hc := entropy_major (hp.proj pair) slot_pos ((optimal_law d).proj pair).2.le
    unfold objective
    linarith

end PLGAPrice
