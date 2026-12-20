module

public import Proofs.AnalyticLogits
public import Proofs.Frame

/-! The embedding frame, shared projections and tied readout in the
specialization with independent key and probe symbols. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Readout
open Matrix Wires Filter Topology Panel Visible Finset
variable {M : ℕ} {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem centered_frame (M : ℕ) (K : Type) [Fintype K] [DecidableEq K]
    (h : 1 + Fintype.card K ≤ M) :
    ∃ E : Matrix (Fin M) K ℝ, Eᵀ * E = 1 ∧ ∀ k, ∑ i, E i k = 0 := by
  obtain ⟨B,hb,hc,_⟩ := frame M 1 (Fintype.card K) h (Matrix.of fun _ _ => 1)
  let f := Fintype.equivFin K
  refine ⟨B.submatrix id f,?_,?_⟩
  · ext i j
    simpa [Matrix.mul_apply,Matrix.one_apply,f.injective.eq_iff] using
      congrArg (fun X => X (f i) (f j)) hb
  · intro k
    simpa [Matrix.mul_apply] using congrArg (fun X => X 0 (f k)) hc

theorem normalized_ray (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (v : Fin M → ℝ)
    (hv : ∑ i, v i = 0) : ∃ c : ℝ, 0 < c ∧ stack es v = c • v := by
  induction es with
  | nil => exact ⟨1,one_pos,(one_smul _ _).symm⟩
  | cons e es ih =>
    obtain ⟨c,hc,eq⟩ := ih (fun k hk => he k (by simp [hk]))
    have hp := he e (by simp)
    let g := Real.sqrt ((∑ i, (c * v i)^2) / (Fintype.card (Fin M) : ℝ) + e)
    have hg : 0 < g := by unfold g; positivity
    refine ⟨c/g,by positivity,?_⟩
    have ha (j) : removeMean (c • v) j = c * v j := by
      simp [removeMean,← Finset.mul_sum,hv]
    funext i
    simp only [stack,eq,unitGain,ha,Pi.smul_apply,smul_eq_mul]
    exact (div_mul_eq_mul_div c g (v i)).symm

theorem projection (E : Matrix (Fin M) K ℝ) (ho : Eᵀ * E = 1) (hc : ∀ k, ∑ i, E i k = 0)
    (es : List ℝ) (he : ∀ e ∈ es, 0 < e)
    (R : K → Mat I) (hr : ∀ k, R k * (R k)ᵀ = 1) (T : K → I → ℝ) :
    ∃ P : Matrix I (Fin M) ℝ, ∀ k, R k *ᵥ P *ᵥ stack es (Eᵀ k) = T k := by
  choose c hp h using fun k => normalized_ray es he (Eᵀ k) (hc k)
  let Z := Matrix.of fun i k => ((R k)ᵀ *ᵥ T k) i / c k
  refine ⟨Z * Eᵀ, fun k => ?_⟩
  have e : Eᵀ *ᵥ Eᵀ k = Pi.single k 1 := by
    funext i
    change (Eᵀ * E) i k = _
    simp [ho,Pi.single_apply,Matrix.one_apply,eq_comm]
  have a : (Z * Eᵀ) *ᵥ stack es (Eᵀ k) = (R k)ᵀ *ᵥ T k := by
    rw [h,mulVec_smul,← mulVec_mulVec,e]
    ext i
    simp [mulVec,dotProduct,Z,mul_div_cancel₀ _ (hp k).ne']
  rw [a,mulVec_mulVec,hr,one_mulVec]

/-- One centered frame suffices for all three shared projections.
Rotations can differ between symbols. Values take the identity rotation. -/
theorem shared_maps {d : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (es : List ℝ) (he : ∀ e ∈ es, 0 < e) :
    ∃ E : Matrix (Fin M) (ZMod d ⊕ Fin (d/2+1)) ℝ, Eᵀ * E = 1 ∧
      (∀ k, ∑ i, E i k = 0) ∧
      ∀ (R : ZMod d ⊕ Fin (d/2+1) → Mat (ZMod d)), (∀ k, R k * (R k)ᵀ = 1) →
      ∀ T : ZMod d ⊕ Fin (d/2+1) → ZMod d → ℝ,
      ∃ P : Matrix (ZMod d) (Fin M) ℝ, ∀ k, R k *ᵥ P *ᵥ stack es (Eᵀ k) = T k := by
  obtain ⟨E,hE,h0⟩ := centered_frame M (ZMod d ⊕ Fin (d/2+1))
    (by rw [Fintype.card_sum,ZMod.card,Fintype.card_fin]; omega)
  exact ⟨E,hE,h0,projection E hE h0 es he⟩


theorem centered_norm (E : Matrix (Fin M) K ℝ) (ho : Eᵀ * E = 1)
    (hc : ∀ k, ∑ i, E i k = 0) (x : K → ℝ) (e : ℝ) :
    unitGain e (E *ᵥ x) = E *ᵥ (fun j => x j / Real.sqrt ((∑ k, x k ^ 2) / M + e)) := by
  have hsum : ∑ i, (E *ᵥ x) i = 0 := by
    simp only [mulVec,dotProduct]
    rw [sum_comm]
    simp [← sum_mul,hc]
  have hm (j) : removeMean (E *ᵥ x) j = (E *ᵥ x) j := by simp [removeMean,hsum]
  have hsq : ∑ i, (E *ᵥ x) i ^ 2 = ∑ k, x k ^ 2 := by
    simp only [sq]
    change (E *ᵥ x) ⬝ᵥ (E *ᵥ x) = x ⬝ᵥ x
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,ho,one_mulVec]
  funext i
  simp only [unitGain,hm,hsq,Fintype.card_fin]
  simp [mulVec,dotProduct,mul_div_assoc,Finset.sum_div]

def mixture {P : Type} (m : ℝ) (z : I → ℝ) (r : P → ℝ) : I ⊕ P → ℝ :=
  Sum.elim (fun i => Real.exp (z i) / weight m z) r

def scatter {P : Type} (x : I ⊕ P → ℝ) : Option I ⊕ P → ℝ
  | .inl none => 0
  | .inl (some i) => x (.inl i)
  | .inr p => x (.inr p)

def tiedOutput {P : Type} [Fintype P] (E : Matrix (Fin M) (I ⊕ P) ℝ)
    (e f m : ℝ) (z : I → ℝ) (r : P → ℝ) :=
  removeMean (scatter (Eᵀ *ᵥ unitGain f (unitGain e (E *ᵥ mixture m z r))))

omit [Fintype K] [DecidableEq K] in
theorem tied_identity {P : Type} [Fintype P] [DecidableEq P] (hM : 0 < M)
    (E : Matrix (Fin M) (I ⊕ P) ℝ) (ho : Eᵀ * E = 1) (hc : ∀ k, ∑ i, E i k = 0)
    (e f m : ℝ) (he : 0 < e) (hf : 0 < f) (hm : 0 < m) (z : I → ℝ) (r : P → ℝ) :
    tiedOutput E e f m z r =
      logits m ((1+f)/M) ((1+f)*(∑ i, r i ^ 2)/M + f*e) r z := by
  let W := weight m z
  let R := ∑ i, r i ^ 2
  let V := ((∑ i, (Real.exp (z i)/W)^2) + R) / M
  let g := Real.sqrt (V + e)
  let k := Real.sqrt (V/g^2 + f)
  have hw : 0 < W := weight_pos hm _
  have hr : 0 ≤ R := by unfold R; positivity
  have hd : W*g*k = denom m ((1+f)/M) ((1+f)*R/M + f*e) z :=
    two_norms M R e f (by positivity) hr he hf hm z
  have h1 : (∑ i, mixture m z r i ^ 2) / M = V := by
    simp [V,R,W,Fintype.sum_sum_type,mixture]
  have h2 : (∑ i, (mixture m z r i / g)^2) / M = V/g^2 := by
    simp only [div_pow,← Finset.sum_div]
    rw [div_right_comm,h1]
  unfold tiedOutput logits
  rw [centered_norm E ho hc,centered_norm E ho hc,mulVec_mulVec,ho,one_mulVec,h1]
  change removeMean (scatter (fun i => (mixture m z r i / g) /
    Real.sqrt ((∑ j, (mixture m z r j/g)^2)/M+f))) =
      removeMean (raw m ((1+f)/M) ((1+f)*R/M + f*e) r z)
  rw [h2]
  congr 1
  funext j
  rcases j with (_|i)|p
  · rfl
  · change Real.exp (z i)/W/g/k = Real.exp (z i) / denom _ _ _ _
    rw [← hd,div_div,div_div,mul_assoc W]
  · change r p/g/k = r p * W / denom _ _ _ _
    rw [← hd,div_div,mul_assoc W,mul_comm (r p) W,mul_div_mul_left _ _ hw.ne']

end PLDR.Metric.Readout
