module

public import Proofs.Postprocess

/-! Active scores with a positive mass of zero keys. In orthonormal
coordinates two successive unit-gain normalizations with fixed residual
orthogonal to the key span give one radial denominator. Key logits are
measured relative to the zero symbol, also after vocabulary centering. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Readout
open Matrix Wires Filter Topology Panel Finset
variable {I U : Type} [Fintype I] [Fintype U]

def weight (m : ℝ) (z : I → ℝ) := m + ∑ i, Real.exp (z i)
def energy (z : I → ℝ) := ∑ i, (Real.exp (z i))^2
def denom (m a b : ℝ) (z : I → ℝ) :=
  Real.sqrt (a * energy z + b * (weight m z)^2)

def raw (m a b : ℝ) (r : U → ℝ) (z : I → ℝ) : Option I ⊕ U → ℝ
  | .inl none => 0
  | .inl (some i) => Real.exp (z i) / denom m a b z
  | .inr j => r j * weight m z / denom m a b z

def logits (m a b : ℝ) (r : U → ℝ) (z : I → ℝ) :=
  removeMean (raw m a b r z)

variable {m a b : ℝ}

theorem weight_pos (hm : 0 < m) (z : I → ℝ) : 0 < weight m z := by
  unfold weight
  positivity

theorem radicand (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (z : I → ℝ) :
    0 < a * energy z + b * (weight m z)^2 := by
  have hw := weight_pos hm z
  unfold energy
  positivity

theorem score_kernel (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (z : ℝ → I → ℝ) (v : I → ℝ) (h : ∀ i, HasDerivAt (fun s => z s i) (v i) 0)
    (r : U → ℝ) :
    (∀ j, DifferentiableAt ℝ (fun s => logits m a b r (z s) j) 0) ∧
    ((∀ j, HasDerivAt (fun s => logits m a b r (z s) j) 0 0) → v = 0) := by
  let E := energy (z 0)
  let W := weight m (z 0)
  let D := denom m a b (z 0)
  let w := ∑ i, Real.exp (z 0 i) * v i
  let e := ∑ i, 2 * Real.exp (z 0 i) ^ 2 * v i
  let u := (a*e + b*(2*W*w))/(2*D)
  have hW : 0 < W := weight_pos hm _
  have hD : 0 < D := Real.sqrt_pos.mpr (radicand hm ha hb _)
  have hw : HasDerivAt (fun s => weight m (z s)) w 0 := by
    exact (HasDerivAt.fun_sum (u:=univ) (fun i _ => (h i).exp)).const_add m
  have he : HasDerivAt (fun s => energy (z s)) e 0 := by
    have hi (i : I) : HasDerivAt (fun s => Real.exp (z s i)^2)
        (2 * Real.exp (z 0 i)^2 * v i) 0 := by
      convert ((h i).exp.pow 2) using 1
      simp
      ring
    exact HasDerivAt.fun_sum fun i _ => hi i
  have hh : HasDerivAt (fun s => weight m (z s)^2) (2*W*w) 0 := by
    simpa [W] using! hw.pow 2
  have hu : HasDerivAt (fun s => denom m a b (z s)) u 0 :=
    ((he.const_mul a).fun_add (hh.const_mul b)).sqrt (radicand hm ha hb _).ne'
  have diff (j) : DifferentiableAt ℝ (fun s => raw m a b r (z s) j) 0 := by
    rcases j with (_|i)|j
    · exact differentiableAt_const _
    · exact (((h i).exp).fun_div hu hD.ne').differentiableAt
    · exact ((hw.const_mul (r j)).fun_div hu hD.ne').differentiableAt
  constructor
  · intro j
    exact (diff j).sub ((DifferentiableAt.fun_sum (u:=univ) (fun i _ => diff i)).div_const _)
  intro hzero
  have eq (i : I) : v i = u / D := by
    have k := (hzero (.inl (some i))).sub (hzero (.inl none))
    have kz : HasDerivAt (fun s => Real.exp (z s i) / denom m a b (z s)) 0 0 := by
      simpa [logits,removeMean,raw,Pi.sub_def] using k
    have hv : (Real.exp (z 0 i)*v i * D - Real.exp (z 0 i)*u) / D^2 = 0 :=
      (((h i).exp).fun_div hu hD.ne').unique kz
    rw [eq_div_iff hD.ne']
    apply mul_left_cancel₀ (Real.exp_pos (z 0 i)).ne'
    rw [← mul_assoc]
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right (pow_ne_zero _ hD.ne'))
  let c := u / D
  have heq : e = 2 * E * c := by
    simp only [e,E,energy,eq,Finset.mul_sum,Finset.sum_mul,c]
  have hwq : w = (W-m) * c := by
    simp only [w,W,weight,eq,add_sub_cancel_left,Finset.sum_mul,c]
  have ueq : u = c * D := (div_mul_cancel₀ u hD.ne').symm
  have eD : D^2 = a * E + b * W^2 := Real.sq_sqrt (radicand hm ha hb _).le
  have eqn : c * D * (2*D) = a*e + b*(2*W*w) :=
    (eq_div_iff (by positivity : 2*D ≠ 0)).mp ueq.symm
  rw [heq,hwq] at eqn
  have hc : (2*b*W*m)*c = 0 := by
    linear_combination eqn - 2*c*eD
  have hcz := (mul_eq_zero.mp hc).resolve_left (by positivity)
  exact funext fun i => (eq i).trans hcz


/-- Scores are evaluated on the additive Gram intervention, with the last
query fixed. The factor h includes the inverse square root of head width. -/
def scores (es : List ℝ) (t : Bool) (δ h : ℝ) (v : I → ℝ)
    (mask : I → I → Bool) (D L : Mat I) (s : ℝ) (j : I) : ℝ :=
  h * ∑ i, v i * entry es t (mask i j) δ j (D i + s • L i)

def tangent (es : List ℝ) (t : Bool) (δ h : ℝ) (v : I → ℝ)
    (mask : I → I → Bool) (D L : Mat I) (j : I) : ℝ :=
  h * ∑ i, v i * fderiv ℝ (entry es t (mask i j) δ j) (D i) (L i)

theorem entry_diff (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (t y : Bool) (δ : ℝ)
    (i : I) (x : I → ℝ) : DifferentiableAt ℝ (entry es t y δ i) x := by
  have st (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (i : I) :
      ContDiffAt ℝ 1 (fun z : I → ℝ => stack es z i) x := by
    induction es generalizing i with
    | nil => exact contDiffAt_apply ℝ (fun _ => ℝ) _ _
    | cons e es ih =>
      have hp := he e (by simp)
      have v (j : I) := ih (fun k hk => he k (by simp [hk])) j
      have w (j : I) : ContDiffAt ℝ 1
          (fun z : I → ℝ => removeMean (stack es z) j) x :=
        (v j).sub ((ContDiffAt.sum (s:=univ) (fun i _ => v i)).div_const _)
      have a := ((ContDiffAt.sum (s:=univ) (fun j _ => (w j).pow 2)).div_const
        (Fintype.card I : ℝ)).add (contDiffAt_const (c:=e))
      have he' : 0 < (∑ j, removeMean (stack es x) j ^ 2) / (Fintype.card I : ℝ) + e := by
        positivity
      exact (w i).div (a.sqrt he'.ne') (Real.sqrt_pos.mpr he').ne'
  have a (r : ℝ) : ContDiffAt ℝ 1 (fun z : I → ℝ =>
      activation (stack es z i+r)) x := by
    have u := (st es he i).add (contDiffAt_const (c:=r))
    exact (u.pow 2).div (contDiffAt_const.add u.neg.exp) (by dsimp; positivity)
  apply ContDiffAt.differentiableAt (n:=1) _ (by decide)
  cases t <;> cases y
  · exact ((a 0).add contDiffAt_const).sub contDiffAt_const
  · exact ((a 1).add contDiffAt_const).sub contDiffAt_const
  · exact contDiffAt_const
  · exact (a 1).add contDiffAt_const

theorem scores_deriv (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ h : ℝ)
    (v : I → ℝ) (mask : I → I → Bool) (D L : Mat I) (j : I) :
    HasDerivAt (fun s => scores es t δ h v mask D L s j) (tangent es t δ h v mask D L j) 0 := by
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have u : HasDerivAt (fun s : ℝ => D i + s • L i) (L i) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (L i)).const_add (D i)
  have z := (entry_diff es he t (mask i j) δ j (D i)).hasFDerivAt
  exact z.comp_hasDerivAt_of_eq 0 u (by simp)


variable {W : Type} [Fintype W]

def direction (basis : W → Mat I) (z : W → ℝ) : Mat I := ∑ w, z w • basis w

theorem contraction (es : List ℝ) (t : Bool) (δ h : ℝ) (hh : h ≠ 0) (v : I → ℝ)
    (mask : I → I → Bool) (D : Mat I) (basis : W → Mat I) (z : W → ℝ) (j : I)
    (hz : tangent es t δ h v mask D (direction basis z) j = 0) :
    (∑ w, ((∑ i, v i * fderiv ℝ (entry es t (mask i j) δ j)
      (D i) (basis w i)) / (slope * gain es)) * z w) = 0 := by
  let f (i : I) := fderiv ℝ (entry es t (mask i j) δ j) (D i)
  have e (i : I) : f i (direction basis z i) = ∑ w, z w * f i (basis w i) := by
    have ht : direction basis z i = ∑ w, z w • basis w i := by
      ext k
      simp [direction,Matrix.sum_apply]
    rw [ht,map_sum]
    simp
  have hv : ∑ i, v i * f i (direction basis z i) = 0 := (mul_eq_zero.mp hz).resolve_left hh
  simp only [e,Finset.mul_sum] at hv
  rw [sum_comm] at hv
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  rw [← zero_div (slope * gain es)]
  congr 1
  rw [← hv]
  apply sum_congr rfl
  intro w _
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by unfold f; ring


variable {d : ℕ} [NeZero d]

def active (x : ZMod d → ℝ) (j : Fin (d/2+1)) (i : ZMod d) := x i ^ j.val
def pickMask (i a : ZMod d) := decide (i ∈ Finset.univ.image (pick (t := d/2) a))

def gram (x : ZMod d → ℝ) (t : Bool) (j : Fin (d/2+1)) : Mat (ZMod d) :=
  ∑ k : Fin (d/2+1), if (if t then k ≤ j else k = j) then
    vecMulVec (active x k) (active x k) else 0

def padding (ν : ℕ) (t : Bool) (j : Fin (d/2+1)) : ℝ :=
  ν + (if t then (j.val : ℝ) + 1 else 1)

/-- Inactive tokens carry zero keys and values. Active keys and values
are the coordinate vectors. A single probe is present for the untied
readout and the whole prefix of probes for the tied readout. -/
def witnessLogits (x : ZMod d → ℝ) (es : List ℝ) (t : Bool) (δ : ℝ) (ν : ℕ)
    (a b : ℝ) (r : Fin (d/2+1) → U → ℝ) (h : ℝ) (j : Fin (d/2+1)) (L : Mat (ZMod d))
    (s : ℝ) : Option (ZMod d) ⊕ U → ℝ :=
  logits (padding ν t j) a b (r j)
    (scores es t δ (h / Real.sqrt d) (active x j) pickMask (h^2 • gram x t j) L s)

theorem cyclic_kernel_at (x : ZMod d → ℝ) (es : List ℝ) (t : Bool) (δ : ℝ)
    (h : ℝ) (hh : h ≠ 0) (D : ℕ → Fin (d/2+1) → Mat (ZMod d)) (n : ℕ)
    (hin : Function.Injective (cyclicPanel es t δ x D n).mulVec)
    (L : Mat (ZMod d)) (hl : L ∈ Visible.space (ZMod d))
    (hz : ∀ j, tangent es t δ h (active x j) pickMask (D n j) L = 0) : L = 0 := by
  let z : Coords d → ℝ := Sym2.lift ⟨fun i j => L i j,
    fun i j => congrArg (fun M : Mat (ZMod d) => M j i) hl.1⟩
  let basis := fun w : Coords d => expand (Pi.single w 1)
  have hL : direction basis z = L := by
    ext i j
    simp [direction,basis,Matrix.sum_apply,expand,Pi.single_apply,mul_ite,z]
  have e : cyclicPanel es t δ x D n *ᵥ z = 0 := by
    funext y
    rcases y with _|⟨a,p⟩
    · change (cyclic x *ᵥ z) none = 0
      rw [cyclic_apply]
      change (average (ZMod d) * L * average (ZMod d)) 0 0 = 0
      rw [hl.2]
      rfl
    · exact contraction es t δ h hh (active x p) pickMask (D n p) basis z a
        (by rw [hL,hz]; rfl)
  have hz' := hin (e.trans (Matrix.mulVec_zero _).symm)
  rw [← hL,hz']
  simp [direction]

theorem visible_logits (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x)
    (es : List ℝ) (hne : es ≠ []) (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ)
    (ν : ℕ) (ha : 0 < a) (hb : 0 < b) (r : Fin (d/2+1) → U → ℝ)
    (h : ℕ → ℝ) (hh : ∀ n, h n ≠ 0) (hs : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ L ∈ Visible.space (ZMod d),
      (∀ j i, DifferentiableAt ℝ (fun s => witnessLogits x es t δ ν a b r (h n) j L s i) 0) ∧
      ((∀ j i, deriv (fun s => witnessLogits x es t δ ν a b r (h n) j L s i) 0 = 0) →
        L = 0) := by
  let D := fun n j => h n ^ 2 • gram x t j
  have w := (cyclic_witness hd es hne he t δ x hx D
    (fun j i => small_gram (gram x t j) h hs i)).2
  filter_upwards [w] with n hin
  intro L hl
  have hp (j : Fin (d/2+1)) : 0 < padding ν t j := by
    unfold padding
    split <;> positivity
  have k (j) := score_kernel (hp j) ha hb _ _
    (scores_deriv es he t δ (h n / Real.sqrt d) (active x j) pickMask (D n j) L) (r j)
  refine ⟨fun j => (k j).1,fun hz => ?_⟩
  apply cyclic_kernel_at x es t δ (h n / Real.sqrt d) (div_ne_zero (hh n) (by positivity))
    D n hin L hl
  intro j
  apply (k j).2
  intro i
  have a0 : DifferentiableAt ℝ
      (fun s => witnessLogits x es t δ ν a b r (h n) j L s i) 0 := (k j).1 i
  have hd0 := a0.hasDerivAt
  rw [hz j i] at hd0
  exact hd0


/-- The effective denominator comes from precisely two suffix normalizations.
The fixed residual has squared length R. The model width is M. -/
theorem two_norms (M R e f : ℝ) (hM : 0 < M) (hR : 0 ≤ R) (he : 0 < e)
    (hf : 0 < f) (hm : 0 < m) (z : I → ℝ) :
    let W := weight m z
    let V := ((∑ i, (Real.exp (z i)/W)^2) + R) / M
    let g := Real.sqrt (V + e)
    let k := Real.sqrt (V/g^2 + f)
    W * g * k = denom m ((1+f)/M) ((1+f)*R/M + f*e) z := by
  intro W V g k
  have hw : 0 < W := weight_pos hm z
  have hv : 0 ≤ V := by unfold V; positivity
  have hg : 0 < g := by unfold g; positivity
  have hk : 0 < k := by unfold k; positivity
  have hg' : g^2 = V+e := Real.sq_sqrt (by positivity)
  have hk' : k^2 = V/g^2+f := Real.sq_sqrt (by positivity)
  have hv' : V = (energy z / W^2 + R) / M := by
    simp only [V,energy,div_pow,Finset.sum_div]
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity : 0 < W*g*k)).mpr
  rw [← sq,mul_pow,mul_pow,hk',mul_assoc (W^2),mul_add (g^2),
    mul_div_cancel₀ V (pow_ne_zero _ hg.ne'),hg',hv']
  change _ = (1+f)/M * energy z + ((1+f)*R/M + f*e) * W^2
  field_simp
  ring

end PLDR.Metric.Readout
