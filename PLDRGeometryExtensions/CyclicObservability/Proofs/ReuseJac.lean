module

public import Proofs.ReuseModel

/-! Injectivity of the differential for repeated symbols, including
a strict subspace of active coordinates. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible Set
open scoped Matrix.Norms.Elementwise ContDiff

variable {I A C : Type} [Fintype I] [Fintype A] [Fintype C] [DecidableEq I]
  (s : Setup I A C) (v : C → I → ℝ) (B : I → I → Bool)

def first (j : C) (h : ℝ) (L : Mat I) :=
  tangent s.es s.tied s.δ 1 (v j) B (h^2 • s.gram j) L

omit [Fintype A] [Fintype C] in
theorem jac_aux (hs : valid s) (h : ℝ) (L : space I) (j : C) (i : A) :
    jac (aux s v B) h L (j,i) =
      change s.coord (s.rot j) (s.rep j) (base s v B j h) (first s v B j h L.val) i := by
  let z (r : ℝ) (k : I) := field s v B j h (r • L.val) k + (h-1)*field s v B j h 0 k
  have he := hs.2.2.2.2.1
  have hd (k : I) : HasDerivAt (fun r => z r k) (first s v B j h L.val k) 0 := by
    have a := scores_deriv s.es he s.tied s.δ 1 (v j) B (h^2 • s.gram j) L.val k
    simpa only [z,field,first,scores,one_mul,Matrix.smul_apply,Pi.smul_apply] using!
      a.add_const ((h-1)*field s v B j h 0 k)
  have hz : z 0 = base s v B j h := by
    funext k
    simp only [z,base,zero_smul]
    ring
  have d := mass_deriv s.coord (s.rot j) (s.rep j) z _ hd i
  rw [hz] at d
  exact (line_derivative _ (analytic_aux s v B he) h L (j,i)).unique d

omit [Fintype A] [Fintype C] in
theorem initial [Nonempty I] (hs : valid s)
    (support : ∀ i, (∀ k, s.coord k ≠ i) → ∀ l, B l i = false)
    (sep : ∀ L : space I, (∀ j, first s v B j 0 L.val = 0) → L.val = 0) :
    Function.Injective (jac (aux s v B) 0) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro L hz
  apply Subtype.ext
  apply sep
  intro j
  obtain ⟨_,_,_,hne,he,hr,hn⟩ := id hs
  refine rotated s.coord (s.rot j) (s.rep j) (hr j) (hn j) _ ?_ ?_
  · intro i hi
    have az (k : I) : (0 : Mat I) k = 0 := rfl
    simp [az,first,tangent,support i hi,differential s.es hne he]
  · funext i
    have hz' := congrFun hz (j,i)
    rw [jac_aux s v B hs,show base s v B j 0 = 0 by funext i; simp [base]] at hz'
    exact hz'

omit [Fintype C] in
theorem actual (hs : valid s) (h : ℝ) (hh : h ≠ 0)
    (inj : Function.Injective (jac (aux s v B) h)) :
    Function.Injective (jac (output s v B) h) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro L hz
  apply inj
  rw [map_zero]
  funext ⟨j,i⟩
  rw [jac_aux s v B hs]
  let z (r : ℝ) (k : I) := h * field s v B j h (r • L.val) k
  let u (r : ℝ) := mass s.coord (s.rot j) (s.rep j) (z r)
  have h0 : z 0 = base s v B j h := by funext k; simp [z,base]
  have he := hs.2.2.2.2.1
  have hd (k : I) : HasDerivAt (fun r => z r k) (h • first s v B j h L.val k) 0 := by
    simpa only [z,field,first,scores,tangent,one_mul,smul_eq_mul,Matrix.smul_apply,Pi.smul_apply]
      using! scores_deriv s.es he s.tied s.δ h (v j) B (h^2 • s.gram j) L.val k
  have dy (k : Option A) : HasDerivAt
      (fun r => logits (s.zeros j) s.a s.b (s.residual j) (u r) k) 0 0 := by
    have dy := line_derivative _ (analytic_output s v B hs) h L (j,k)
    rw [hz] at dy
    exact dy
  have du := mass_deriv s.coord (s.rot j) (s.rep j) z (h • first s v B j h L.val) hd
  have q := recover_mass (hs.2.2.1 j) hs.1 hs.2.1 (s.residual j) u
    (fun k => positive _ _ _ _ k) _ du dy
  have e := congrFun q i
  rw [h0] at e
  apply mul_left_cancel₀ hh
  simp only [change,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e ⊢
  split_ifs at e ⊢ <;> nlinarith

theorem generic [Nonempty I] (hs : valid s)
    (support : ∀ i, (∀ k, s.coord k ≠ i) → ∀ l, B l i = false)
    (sep : ∀ L : space I, (∀ j, first s v B j 0 L.val = 0) → L.val = 0) :
    IsOpen {h | Function.Injective (jac (output s v B) h)} ∧
    Dense {h | Function.Injective (jac (output s v B) h)} := by
  have d := (generic_jac _ (analytic_aux s v B hs.2.2.2.2.1) 0
    (initial s v B hs support sep)).2
  obtain ⟨h,hp,hi⟩ := d.inter_open_nonempty (Set.Ioi 0) isOpen_Ioi Set.nonempty_Ioi
  exact generic_jac _ (analytic_output s v B hs) h (actual s v B hs h (ne_of_gt hp) hi)

end PLDR.Metric.Reuse
