module

public import Proofs.Readout

/-! Analytic centered logits in the model parameters and a Gram intervention.
It suffices that the family contain the explicit orthonormal-coordinate
witness along a vanishing sequence. No rank or Jacobian factorization
is assumed. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Readout
open Matrix Wires Filter Topology Panel Visible
open scoped Matrix.Norms.Elementwise

variable {Θ I J : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype I] [Fintype J]

def jac (A : J → Θ × Mat I → ℝ) (θ : Θ) : space I →ₗ[ℝ] J → ℝ where
  toFun L j := fderiv ℝ (A j) (θ,0) (0,L.val)
  map_add' L R := by
    funext j
    change fderiv ℝ (A j) (θ,0) (0,L.val+R.val) = _
    rw [show ((0:Θ),L.val+R.val) = (0,L.val) + (0,R.val) by simp,map_add]
    rfl
  map_smul' c L := by
    funext j
    change fderiv ℝ (A j) (θ,0) (0,c • L.val) = _
    rw [show ((0:Θ),c • L.val) = c • (0,L.val) by simp,map_smul]
    rfl

omit [Fintype J] in
theorem line_derivative (A : J → Θ × Mat I → ℝ)
    (ha : ∀ j θ, AnalyticAt ℝ (A j) (θ,0)) (θ : Θ) (L : space I) (j : J) :
    HasDerivAt (fun s : ℝ => A j (θ,s • L.val)) (jac A θ L j) 0 := by
  have u : HasDerivAt (fun s : ℝ => (θ,s • L.val)) (0,L.val) 0 := by
    simpa only [one_smul] using!
      (hasDerivAt_const (0:ℝ) θ).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const L.val)
  exact (ha j θ).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 u (by simp)

theorem analytic_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Θ × E → ℝ) (θ : Θ) (ha : AnalyticAt ℝ A (θ,0)) (v : E) :
    AnalyticAt ℝ (fun x : Θ => fderiv ℝ A (x,0) (0,v)) θ := by
  have g := ha.fderiv.comp_of_eq ((ContinuousLinearMap.inl ℝ Θ E).analyticAt θ) rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0:Θ),v)).analyticAt _).comp g

theorem generic_jac (A : J → Θ × Mat I → ℝ)
    (ha : ∀ j θ, AnalyticAt ℝ (A j) (θ,0)) (θ₀ : Θ) (h : Function.Injective (jac A θ₀)) :
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by
  let T := Fin (Module.finrank ℝ (space I))
  let E : (T → ℝ) ≃ₗ[ℝ] space I := (Module.finBasis ℝ (space I)).equivFun.symm
  let M := fun θ => LinearMap.toMatrix' ((jac A θ).comp E.toLinearMap)
  have iff (θ : Θ) : Function.Injective (M θ).mulVec ↔ Function.Injective (jac A θ) := by
    have hm (u : T → ℝ) : M θ *ᵥ u = jac A θ (E u) := LinearMap.toMatrix'_mulVec _ _
    constructor
    · intro H x y e
      obtain ⟨u,rfl⟩ := E.surjective x
      obtain ⟨v,rfl⟩ := E.surjective y
      exact congrArg E (H (by rw [hm,hm,e]))
    · intro H u v e
      rw [hm,hm] at e
      exact E.injective (H e)
  have analytic (i : J) (w : T) (θ : Θ) : AnalyticAt ℝ (fun x => M x i w) θ := by
    let L := E (Pi.single w 1)
    simp only [M,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
    exact analytic_direction (A i) θ (ha i θ) L.val
  classical
  simp_rw [← iff]
  apply generic_of_limit M analytic (fun _ => θ₀) (fun _ => (1 : Matrix J J ℝ)) (M θ₀)
    ((iff θ₀).mpr h)
  simp


variable {d : ℕ} [NeZero d] {U : Type} [Fintype U]

/-- A family containing the explicit score and centered readout functions
as specializations has generic full rank on the centered symmetric space. -/
theorem generic_witness (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x)
    (es : List ℝ) (hne : es ≠ []) (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ)
    (ν : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (r : Fin (d/2+1) → U → ℝ)
    (h : ℕ → ℝ) (hh : ∀ n, h n ≠ 0) (hs : Tendsto h atTop (𝓝 0))
    (A : (Fin (d/2+1) × (Option (ZMod d) ⊕ U)) → Θ × Mat (ZMod d) → ℝ)
    (han : ∀ j θ, AnalyticAt ℝ (A j) (θ,0))
    (p : ℕ → Θ)
    (realize : ∀ n j i L (s : ℝ), A (j,i) (p n,s • L) =
      witnessLogits x es t δ ν a b r (h n) j L s i) :
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by
  obtain ⟨n,hn⟩ := (visible_logits hd x hx es hne he t δ ν ha hb r h hh hs).exists
  apply generic_jac A han (p n)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro L hL
  apply Subtype.ext
  apply (hn L.val L.property).2
  intro j i
  have hz := (line_derivative A han (p n) L (j,i)).deriv
  simp only [realize,hL,Pi.zero_apply] at hz
  exact hz

end PLDR.Metric.Readout
