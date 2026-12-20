module

public import Proofs.ReuseLayout

/-! Realization of all prescribed endpoint queries, first-occurrence keys
and values by shared maps in model coordinates. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible
open scoped Matrix.Norms.Elementwise

variable {I A C : Type} {M : ℕ} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] (r : Layout I A C) (p : Floors)

omit [Fintype A] [DecidableEq A] in
theorem presets (hr : r.valid) (v : C → I → ℝ) :
    ∃ Q : Option A → I → ℝ, ∀ j, lastRot r j *ᵥ Q (r.endpoint j) =
      Real.sqrt (Fintype.card I) • v j := by
  classical
  let t (j : C) := (lastRot r j)ᵀ *ᵥ (Real.sqrt (Fintype.card I) • v j)
  refine ⟨Function.extend r.endpoint t 0,fun j => ?_⟩
  rw [hr.2.2.2.2.2.2.extend_apply t]
  simp only [t,mulVec_mulVec,last_orth r hr,one_mulVec]

theorem projections (hr : r.valid) (hp : p.valid) (hm : 1 + Fintype.card A ≤ M)
    (ι : A → I) (Q : Option A → I → ℝ) :
    ∃ P : Params I A M, P.1ᵀ * P.1 = 1 ∧ (∀ k, ∑ i, P.1 i k = 0) ∧
      query p P = Q ∧ (∀ i, key r p P i = Pi.single (ι i) 1) ∧
      ∀ i, value p P i = Pi.single i 1 := by
  obtain ⟨E,ho,hc⟩ := centered_frame M A hm
  obtain ⟨X,hX⟩ := projection E ho hc p.before hp.1 (fun _ => (1:Mat I)) (by simp)
    (fun i => Q (some i) - Q none)
  obtain ⟨K,hK⟩ := projection E ho hc p.before hp.1 r.firstRot hr.1
    (fun i => Pi.single (ι i) 1)
  obtain ⟨V,hV⟩ := projection E ho hc p.before hp.1 (fun _ => (1:Mat A)) (by simp)
    (fun i => Pi.single i 1)
  refine ⟨(E,X,Q none,K,V),ho,hc,?_,hK,?_⟩
  · funext u
    cases u with
    | none => rfl
    | some i =>
      have h := hX i
      rw [one_mulVec] at h
      simp [query,state,h]
  · simpa [value,state] using hV

omit [DecidableEq I] [DecidableEq A] in
theorem gram_scale (Q : Option A → I → ℝ) (h : ℝ) (j : C) :
    gram r (h • Q) j = h^2 • gram r Q j := by
  have g (u : I → ℝ) : vecMulVec (h • u) (h • u) = (h^2) • vecMulVec u u := by
    ext i k
    simp [vecMulVec]
    ring
  simp only [gram,Pi.smul_apply,mulVec_smul,g,smul_add,Finset.smul_sum,smul_ite,smul_zero]

theorem setup_valid (hr : r.valid) (hp : p.valid) (hm : 0 < M) (ι : A → I)
    (Q : Option A → I → ℝ) : valid (setup r p M ι Q) := by
  have hf := hp.2.2.2.2.1
  have he := hp.2.2.2.1
  refine ⟨?_,?_,?_,hp.2.1,hp.2.2.1,hr.2.1,hr.2.2.1⟩
  · simp only [setup]; positivity
  · simp only [setup]; positivity
  · intro j
    simp only [setup,Nat.cast_pos]
    exact hr.2.2.2.1 j

theorem realize [Nonempty I] (hr : r.valid) (hp : p.valid) (hm : 1 + Fintype.card A ≤ M)
    (ι : A → I) (v : C → I → ℝ) (B : I → I → Bool) :
    ∃ s : Setup I A C, valid s ∧ s.coord = ι ∧ ∀ h : ℝ,
      ∃ P : Params I A M, P.1ᵀ * P.1 = 1 ∧ (∀ k, ∑ i, P.1 i k = 0) ∧
        ∀ u L, native r p M B u (P,L) = output s v B u (h,L) := by
  obtain ⟨Q,hQ⟩ := presets r hr v
  let s := setup r p M ι Q
  refine ⟨s,setup_valid r p hr hp (by omega) ι Q,rfl,fun h => ?_⟩
  obtain ⟨P,ho,hc,hq,hk,hv⟩ := projections r p hr hp hm ι (h • Q)
  have sc (j : C) (L : Mat I) :
      score r p B P L j = fun k => h * field s v B j h L k := by
    funext k
    simp only [score,hq,gram_scale,Pi.smul_apply,mulVec_smul,hQ,smul_eq_mul,field,s,setup]
    have a : Real.sqrt (Fintype.card I) ≠ 0 := by positivity
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intros
    field_simp
  have wt (j : C) (z : I → ℝ) : weights r p P j z = mass ι (r.relative j) (r.repeated j) z := by
    funext i
    simp [weights,hk,mass]
  have mixeq (j : C) (u : A → ℝ) : mix r p P j u = hidden (r.padding j) (skip r j) u := by
    funext i
    simp [mix,hv,Pi.single_apply,mul_ite,hidden]
  refine ⟨P,ho,hc,fun u L => ?_⟩
  simp only [native,sc,wt,mixeq,read_eq p hp (show 0 < M by omega) P.1 ho hc]
  rfl

end PLDR.Metric.Reuse
