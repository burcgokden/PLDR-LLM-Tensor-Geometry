module

public import RealCore.Matrix

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

noncomputable section
namespace PLDR.Wires
open Matrix
variable {I : Type} [Fintype I]
def recover (E : Mat I) : Mat I →ₗ[ℝ] Mat I where
  toFun R := R + Rᵀ * E
  map_add' X Y := by simp only [transpose_add,add_mul]; abel
  map_smul' t X := by
    simp only [RingHom.id_apply, transpose_smul, smul_mul_assoc, smul_add]

variable [DecidableEq I]
/-- On a symmetric slice L, R = LC recovers the projection L - ELE. -/
theorem recover_identity (L E : Mat I) (hl : Lᵀ = L) (he : Eᵀ = E) :
    recover E (L * (1 - E)) = L - E * L * E := by
  change L * (1 - E) + (L * (1 - E))ᵀ * E = _
  rw [transpose_mul,transpose_sub,transpose_one,he,hl]
  simp only [mul_sub,sub_mul,Matrix.one_mul,Matrix.mul_one]
  abel

def average (I : Type) [Fintype I] : Mat I :=
  Matrix.of fun _ _ => 1 / (Fintype.card I : ℝ)

end PLDR.Wires
end
/-! Centered Gram response at fixed decoder inputs. The readout derivative
is a supplied linear map. No neural-network semantics are assumed. -/
noncomputable section
namespace PLDR.Response
open Matrix
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] [DecidableEq B]
omit [Fintype E] in
theorem gram_panel (Q : Matrix A E ℝ) (U : Matrix A B ℝ)
    (Z : Matrix B E ℝ) (h : Uᵀ * U = 1) (h0 : Qᵀ * U = 0) :
    (Q + U * Z)ᵀ * (Q + U * Z) = Qᵀ * Q + Zᵀ * Z := by
  have h1 : Uᵀ * Q = 0 := by
    simpa using congrArg Matrix.transpose h0
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul,
             Matrix.mul_add, Matrix.mul_assoc, h1, Matrix.mul_zero,
             add_zero]
  rw [← Matrix.mul_assoc Qᵀ U Z, h0, Matrix.zero_mul, zero_add]
  rw [← Matrix.mul_assoc Uᵀ U Z, h, Matrix.one_mul]

omit [Fintype E] [DecidableEq B] in
theorem gram_cross (X Y : Matrix B E ℝ) :
    (X+Y)ᵀ * (X+Y) - Xᵀ * X - Yᵀ * Y = Xᵀ * Y + Yᵀ * X := by
  simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  abel

section QuadraticPath
open Filter Topology

/-- The derivative in t at zero is s times the derivative along B at D + s² A.
The outer difference quotient only needs continuity of that derivative at D. -/
theorem mixed_quadratic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (D A B C : E)
    (hd : ∀ᶠ x in 𝓝 D, DifferentiableAt ℝ f x)
    (hc : ContinuousAt (fderiv ℝ f) D) :
    HasDerivAt (fun s : ℝ =>
      deriv (fun t : ℝ => f (D + s^2 • A + t • (s • B + t • C))) 0)
      (fderiv ℝ f D B) 0 := by
  let u := fun s : ℝ => D + s^2 • A
  have hu : Tendsto u (𝓝 0) (𝓝 D) := by
    have hu' : Continuous u := by unfold u; fun_prop
    simpa [u] using (hu'.tendsto 0)
  have he : (fun s : ℝ => deriv (fun t : ℝ =>
      f (D + s^2 • A + t • (s • B + t • C))) 0) =ᶠ[𝓝 0]
      (fun s : ℝ => s • fderiv ℝ f (u s) B) := by
    filter_upwards [hu.eventually hd] with s hs
    let v := fun t : ℝ => u s + t • (s • B + t • C)
    have hv : HasDerivAt v (s • B) 0 := by
      have hi := hasDerivAt_id' (0:ℝ)
      simpa only [v, zero_smul, add_zero, zero_add, one_smul, smul_zero, Pi.add_apply] using! (hasDerivAt_const (0:ℝ) (u s)).add
        (hi.smul ((hasDerivAt_const (0:ℝ) (s • B)).add (hi.smul_const C)))
    have hw : DifferentiableAt ℝ f (v 0) := by simpa [v]
    change deriv (f ∘ v) 0 = _
    simpa only [show v 0 = u s by simp [v], map_smul] using
      (hw.hasFDerivAt.comp_hasDerivAt 0 hv).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht : Tendsto (fun s => fderiv ℝ f (u s) B) (𝓝 0) (𝓝 (fderiv ℝ f D B)) :=
    ((ContinuousLinearMap.apply ℝ F B).continuous.tendsto _).comp (hc.tendsto.comp hu)
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  simp [inv_smul_smul₀ hs]
end QuadraticPath

variable {I : Type} [Fintype I] [DecidableEq I]
open PLDR.Wires

/-- Invert the derivative on the projected slice, then restore row centering. -/
theorem response_retraction {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (J : Mat I →ₗ[ℝ] Y) (K : Y →ₗ[ℝ] Mat I) (L E : Mat I)
    (hs : Lᵀ = L) (he : Eᵀ = E) (hp : E * E = E)
    (hinv : ∀ M : Mat I, Mᵀ = M → E * M * E = 0 → K (J M) = M) :
    K (J (recover E (L * (1-E)))) * (1-E) = L * (1-E) := by
  rw [recover_identity L E hs he]
  have h : E * (L - E * L * E) * E = 0 := by
    rw [mul_sub, sub_mul, ← Matrix.mul_assoc E (E * L), ← Matrix.mul_assoc E E,
        hp, Matrix.mul_assoc (E * L) E E, hp, sub_self]
  have hsym : (L - E * L * E)ᵀ = L - E * L * E := by
    rw [transpose_sub, transpose_mul, transpose_mul, hs, he, Matrix.mul_assoc]
  rw [hinv _ hsym h, sub_mul, Matrix.mul_assoc (E * L) E, mul_sub E, Matrix.mul_one,
      hp, sub_self, Matrix.mul_zero, sub_zero]

/-- Once all centered rows are visible, no symmetric quotient direction
can be hidden. The decoder construction providing the rows is external. -/
theorem row_visibility (L E : Mat I) (hs : Lᵀ = L) (he : Eᵀ = E)
    (hquot : E * L * E = 0) (hrows : L * (1-E) = 0) : L = 0 := by
  have h := recover_identity L E hs he
  rw [hrows, map_zero, hquot, sub_zero] at h
  exact h.symm

/-- Output flattening covariance, given the orthogonal row identity for
the repeated projected input map F. -/
theorem response_covariance {O V T : Type} [Fintype V] [Fintype T] [DecidableEq V]
    (J : Matrix O V ℝ) (F : Matrix V T ℝ) (s : ℝ) (hf : F * Fᵀ = s • 1) :
    (J * F) * (J * F)ᵀ = s • (J * Jᵀ) := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F, hf,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

omit [DecidableEq I] in
/-- Each prefix factors through a separate d-dimensional row. -/
theorem panel_rank {V O : Type} [Fintype V] [Fintype O]
    (P : Matrix V I ℝ) (B : Matrix I O ℝ) :
    (P * B).rank ≤ Fintype.card I :=
  le_trans (Matrix.rank_mul_le_left P B) (Matrix.rank_le_card_width P)

theorem anchor_difference {V Y : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y] (L : V →ₗ[ℝ] Y) (g a : V) (w : ℝ) :
    w • L (g - a) = w • L g - w • L a := by
  rw [map_sub, smul_sub]
end PLDR.Response
