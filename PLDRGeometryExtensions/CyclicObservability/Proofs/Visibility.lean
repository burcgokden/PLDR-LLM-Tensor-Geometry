module

public import Proofs.Analytic

/-! A cyclic panel on the symmetric quotient. One extra coordinate
records the scalar constraint defining the quotient representative.
It consumes no observation slot. -/
@[expose] public section
noncomputable section
namespace PLDR.Panel
open Matrix PLDR.Wires Filter Topology
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d]
abbrev Coords (d : ℕ) := Sym2 (ZMod d)
abbrev Outputs (d k : ℕ) := Option (ZMod d × Fin k)

def expand (z : Coords d → ℝ) : Mat (ZMod d) := Matrix.of fun i j => z s(i,j)

def samples (x : ZMod d → ℝ) (z : Coords d → ℝ) : Outputs d (d/2+1) → ℝ
  | none => (average (ZMod d) * expand z * average (ZMod d)) 0 0
  | some (a,p) => moment x (expand z * (1 - average (ZMod d))) a p

def sampleMap (x : ZMod d → ℝ) :
    (Coords d → ℝ) →ₗ[ℝ] (Outputs d (d/2+1) → ℝ) where
  toFun := samples x
  map_add' z w := by
    have eq : expand (z+w) = expand z + expand w := rfl
    funext i
    cases i <;> simp [samples, eq, Matrix.mul_add, moment,
      add_mul, Finset.sum_add_distrib]
  map_smul' a z := by
    have eq : expand (a • z) = a • expand z := rfl
    funext i
    cases i <;> simp [samples, eq,
      moment, Finset.mul_sum, mul_assoc]

def cyclic (x : ZMod d → ℝ) : Matrix (Outputs d (d/2+1)) (Coords d) ℝ :=
  Matrix.of fun i j => samples x (Pi.single j 1) i

theorem cyclic_apply (x : ZMod d → ℝ) (z : Coords d → ℝ) :
    cyclic x *ᵥ z = samples x z := by
  change (LinearMap.toMatrix' (sampleMap x)) *ᵥ z = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem full (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x) :
    Function.Injective (cyclic x).mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  rw [mulVecLin_apply, cyclic_apply] at hz
  have h : expand z = 0 := by
    apply cyclic_kernel (t := d/2) (by omega) (by omega) (by omega) x hx
    · ext i j
      simp [expand, Sym2.eq_swap]
    · ext i j
      exact congrFun hz none
    · intro a p
      exact congrFun hz (some (a,p))
  funext q
  induction q using Sym2.inductionOn with
  | _ i j => exact congrArg (fun M => M i j) h

/-- Every linear measurement with at most d real numbers per call
and a single auxiliary constraint needs at least floor(d/2)+1 calls. -/
theorem minimal (hd : 3 ≤ d) (k : ℕ) (M : Matrix (Outputs d k) (Coords d) ℝ)
    (hM : Function.Injective M.mulVec) : d/2+1 ≤ k := by
  have hi : Function.Injective M.mulVecLin := hM
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi, Coords, Outputs, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Sym2.card, ZMod.card, Nat.choose_two_right, Nat.add_sub_cancel] at h
  let t := d/2
  by_cases e : d = 2*t
  · apply (call_bound t k (by omega)).mp
    rw [← e, Nat.mul_comm d (d+1), Nat.mul_comm k]
    omega
  · have f : d = 2*t+1 := by omega
    apply (PLDR.OddPanel.call_bound t k (by omega)).mp
    rw [show 2*t+2 = d+1 by omega, ← f, Nat.mul_comm d (d+1), Nat.mul_comm k]
    omega

theorem generic_panel {Θ J : Type} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x)
    (A : Θ → Matrix J (Coords d) ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun y => A y i j) θ)
    (u : ℕ → Θ) (L : ℕ → Matrix (Outputs d (d/2+1)) J ℝ)
    (ht : Tendsto (fun n => L n * A (u n)) atTop (𝓝 (cyclic x))) :
    IsOpen {y | Function.Injective (A y).mulVec} ∧ Dense {y | Function.Injective (A y).mulVec} :=
  generic_of_limit A ha u L _ (full hd x hx) ht

/-- The mixed derivative along two orthogonal-panel perturbations is
the differential at the Gram, evaluated on their symmetric cross term. -/
theorem gram_response {S B I F : Type} [Fintype S] [Fintype I] [Fintype B] [DecidableEq B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : Matrix S I ℝ) (U : Matrix S B ℝ) (X Y : Matrix B I ℝ)
    (h : Uᵀ * U = 1) (ho : Qᵀ * U = 0) (f : Mat I → F)
    (hd : ∀ᶠ M in 𝓝 (Qᵀ * Q), DifferentiableAt ℝ f M)
    (hc : ContinuousAt (fderiv ℝ f) (Qᵀ * Q)) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      let Z := Q + U * (s • X + t • Y)
      f (Zᵀ * Z)) 0)
      (fderiv ℝ f (Qᵀ * Q) (Xᵀ * Y + Yᵀ * X)) 0 := by
  have eq (s t : ℝ) :
      (Q + U * (s • X + t • Y))ᵀ * (Q + U * (s • X + t • Y)) =
        Qᵀ * Q + s^2 • (Xᵀ * X) + t • (s • (Xᵀ * Y + Yᵀ * X) + t • (Yᵀ * Y)) := by
    rw [PLDR.Response.gram_panel Q U _ h ho]
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, sq, mul_comm s t]
    abel
  simp only [eq]
  exact PLDR.Response.mixed_quadratic f _ _ _ _ hd hc

end PLDR.Panel
