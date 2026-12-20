module

public import Proofs.Lift

/-! A repeated symbol contributes a sum of exponentials to its mass.
The residual can lie in the same span as the values. The zero symbol
fixes the additive logit shift, and its positive mass fixes scale. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible
open scoped Matrix.Norms.Elementwise ContDiff

variable {I A : Type} [Fintype I] [Fintype A]

def total (m : ℝ) (u : A → ℝ) := m + ∑ i, u i
def hidden (m : ℝ) (r u : A → ℝ) (i : A) := r i + u i / total m u
def scale (a b : ℝ) (x : A → ℝ) := Real.sqrt (a * (∑ i, x i ^ 2) + b)
def raw (a b : ℝ) (x : A → ℝ) : Option A → ℝ
  | none => 0
  | some i => x i / scale a b x

def logits (m a b : ℝ) (r u : A → ℝ) := removeMean (raw a b (hidden m r u))

variable {m a b : ℝ}

theorem recover_hidden (ha : 0 < a) (hb : 0 < b)
    (x : ℝ → A → ℝ) (v : A → ℝ) (h : ∀ i, HasDerivAt (fun s => x s i) (v i) 0)
    (zero : ∀ j, HasDerivAt (fun s => removeMean (raw a b (x s)) j) 0 0) : v = 0 := by
  let E := ∑ i, x 0 i ^ 2
  let e := ∑ i, 2 * x 0 i * v i
  let D := scale a b (x 0)
  let d := a * e / (2*D)
  have hp : 0 < a * E + b := by unfold E; positivity
  have hD : 0 < D := Real.sqrt_pos.mpr hp
  have he : HasDerivAt (fun s => ∑ i, x s i ^ 2) e 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using! (h i).pow 2
  have hd : HasDerivAt (fun s => scale a b (x s)) d 0 :=
    ((he.const_mul a).add_const b).sqrt hp.ne'
  let c := d / D
  have eq (i : A) : v i = x 0 i * c := by
    have hz : HasDerivAt (fun s => x s i / scale a b (x s)) 0 0 := by
      simpa [removeMean, raw,Pi.sub_def] using (zero (some i)).sub (zero none)
    have hv : (v i * D - x 0 i * d) / D^2 = 0 := ((h i).fun_div hd hD.ne').unique hz
    rw [show c = d / D from rfl,← mul_div_assoc,eq_div_iff hD.ne']
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right (pow_ne_zero _ hD.ne'))
  have heq : e = 2 * E * c := by
    simp only [e,E,eq,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have ed : d = c * D := (div_mul_cancel₀ d hD.ne').symm
  have eD : D^2 = a * E + b := Real.sq_sqrt hp.le
  have eqn : c * D * (2*D) = a * e := (eq_div_iff (by positivity : 2*D ≠ 0)).mp ed.symm
  rw [heq] at eqn
  have hc : (2*b)*c = 0 := by linear_combination eqn - 2*c*eD
  have hcz := (mul_eq_zero.mp hc).resolve_left (by positivity)
  exact funext fun i => (eq i).trans (by simp [hcz])

theorem recover_mass (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (r : A → ℝ) (u : ℝ → A → ℝ) (hu : ∀ i, 0 < u 0 i)
    (v : A → ℝ) (h : ∀ i, HasDerivAt (fun s => u s i) (v i) 0)
    (zero : ∀ j, HasDerivAt (fun s => logits m a b r (u s) j) 0 0) : v = 0 := by
  let W := total m (u 0)
  let w := ∑ i, v i
  have hW : 0 < W := add_pos_of_pos_of_nonneg hm (sum_nonneg fun i _ => (hu i).le)
  have hw : HasDerivAt (fun s => total m (u s)) w 0 :=
    (HasDerivAt.fun_sum (u:=univ) (fun i _ => h i)).const_add m
  have hx (i : A) : HasDerivAt (fun s => hidden m r (u s) i)
      ((v i * W - u 0 i * w) / W^2) 0 :=
    ((h i).fun_div hw hW.ne').const_add (r i)
  have e := recover_hidden ha hb _ _ hx zero
  have eq (i : A) : v i * W = u 0 i * w :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp (congrFun e i)).resolve_right (pow_ne_zero _ hW.ne'))
  have wh : w * W = (∑ i, u 0 i)*w := by
    rw [show w = ∑ i, v i from rfl,Finset.sum_mul,Finset.sum_mul]
    exact sum_congr rfl fun i _ => eq i
  have h0 : w * m = 0 := by unfold W total at wh; linarith
  have wz := (mul_eq_zero.mp h0).resolve_right hm.ne'
  exact funext fun i => (mul_eq_zero.mp ((eq i).trans (by simp [wz]))).resolve_right hW.ne'

/-- The key at the first occurrence is a coordinate vector. The second
key, when present, is its image under the relative rotation. -/
def mass (ι : A → I) (R : Mat I) (rep : A → Bool) (z : I → ℝ) (i : A) :=
  Real.exp (z (ι i)) + if rep i then Real.exp ((R *ᵥ z) (ι i)) else 0

def change (ι : A → I) (R : Mat I) (rep : A → Bool) (z v : I → ℝ) (i : A) :=
  Real.exp (z (ι i)) * v (ι i) +
    if rep i then Real.exp ((R *ᵥ z) (ι i)) * (R *ᵥ v) (ι i) else 0

omit [Fintype A] in
theorem positive (ι : A → I) (R : Mat I) (rep : A → Bool) (z : I → ℝ) (i : A) :
    0 < mass ι R rep z i := by unfold mass; split <;> positivity

omit [Fintype A] in
theorem mass_deriv (ι : A → I) (R : Mat I) (rep : A → Bool) (z : ℝ → I → ℝ)
    (v : I → ℝ) (hz : ∀ i, HasDerivAt (fun s => z s i) (v i) 0) (i : A) :
    HasDerivAt (fun s => mass ι R rep (z s) i) (change ι R rep (z 0) v i) 0 := by
  have r : HasDerivAt (fun s => (R *ᵥ z s) (ι i)) ((R *ᵥ v) (ι i)) 0 :=
    HasDerivAt.fun_sum (u:=univ) fun j _ => (hz j).const_mul (R (ι i) j)
  by_cases h : rep i
  · simp only [mass,change,h,ite_true]
    exact (hz _).exp.fun_add r.exp
  · simp [mass,change,h]
    exact (hz _).exp

omit [Fintype A] in
/-- The score differential is supported on active coordinates at zero
Gram. This argument includes the case of a proper coordinate subspace. -/
theorem rotated [DecidableEq I] (ι : A → I) (R : Mat I) (rep : A → Bool)
    (hr : Rᵀ * R = 1) (hn : ∀ z : I → ℝ, R *ᵥ z = -z → z = 0)
    (v : I → ℝ) (hs : ∀ i, (∀ k, ι k ≠ i) → v i = 0)
    (hz : change ι R rep 0 v = 0) : v = 0 := by
  have ortho : v ⬝ᵥ (v + R *ᵥ v) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : ∃ k, ι k = i
    · obtain ⟨k,rfl⟩ := h
      have a := congrFun hz k
      by_cases r : rep k
      · simp [change,r] at a
        simp [a]
      · simp [change,r] at a
        simp [a]
    · rw [hs i (not_exists.mp h),zero_mul]
  have iso : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hr,one_mulVec]
  have e : v + R *ᵥ v = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [add_dotProduct,ortho,zero_add,dotProduct_add,iso,dotProduct_comm (R *ᵥ v)]
    rw [dotProduct_add,add_comm] at ortho
    exact ortho
  exact hn v (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e))

end PLDR.Metric.Reuse
