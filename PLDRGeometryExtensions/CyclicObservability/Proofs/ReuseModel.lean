module

public import Proofs.ReuseOutput

/-! The repeated-symbol specialization in active embedding coordinates.
The constant in the score derivative is factored out before setting
the query scale to zero. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible
open scoped Matrix.Norms.Elementwise ContDiff

structure Setup (I A C : Type) where
  coord : A → I
  rot : C → Mat I
  rep : C → A → Bool
  residual : C → A → ℝ
  zeros : C → ℝ
  gram : C → Mat I
  a : ℝ
  b : ℝ
  es : List ℝ
  tied : Bool
  δ : ℝ

variable {I A C : Type} [Fintype I] [Fintype A] [Fintype C]
  (s : Setup I A C) (v : C → I → ℝ) (B : I → I → Bool)

def valid [DecidableEq I] : Prop :=
  0 < s.a ∧ 0 < s.b ∧ (∀ j, 0 < s.zeros j) ∧ s.es ≠ [] ∧
  (∀ e ∈ s.es, 0 < e) ∧ (∀ j, (s.rot j)ᵀ * s.rot j = 1) ∧
  (∀ j (z : I → ℝ), s.rot j *ᵥ z = -z → z = 0)

def field (j : C) (h : ℝ) (L : Mat I) (k : I) :=
  ∑ i, v j i * entry s.es s.tied (B i k) s.δ k ((h^2 • s.gram j) i + L i)

def base (j : C) (h : ℝ) (k : I) := h * field s v B j h 0 k

/-- The first derivative of these masses removes the factor h from
the derivative of the actual masses. Their values at L = 0 agree. -/
def aux (u : C × A) (y : ℝ × Mat I) :=
  mass s.coord (s.rot u.1) (s.rep u.1)
    (fun i => field s v B u.1 y.1 y.2 i + (y.1-1)*field s v B u.1 y.1 0 i) u.2

def output (u : C × Option A) (y : ℝ × Mat I) :=
  logits (s.zeros u.1) s.a s.b (s.residual u.1)
    (mass s.coord (s.rot u.1) (s.rep u.1)
      (fun i => y.1 * field s v B u.1 y.1 y.2 i)) u.2

omit [Fintype A] [Fintype C] in
theorem smooth_mass {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X → I → ℝ} {x : X} (hz : ∀ i, ContDiffAt ℝ ω (fun y => z y i) x)
    (j : C) (i : A) : ContDiffAt ℝ ω (fun y => mass s.coord (s.rot j) (s.rep j) (z y) i) x := by
  have r : ContDiffAt ℝ ω (fun y => (s.rot j *ᵥ z y) (s.coord i)) x :=
    ContDiffAt.sum (s:=univ) fun k _ => contDiffAt_const.mul (hz k)
  cases h : s.rep j i
  · simp only [mass,h,Bool.false_eq_true,ite_false,add_zero]
    exact (hz _).exp
  · simp only [mass,h,ite_true]
    exact (hz _).exp.add r.exp

omit [Fintype A] [Fintype C] in
theorem smooth_field (he : ∀ e ∈ s.es, 0 < e)
    (L : ℝ × Mat I → Mat I) (x : ℝ × Mat I)
    (hl : ∀ i k, ContDiffAt ℝ ω (fun y => L y i k) x) (j : C) (k : I) :
    ContDiffAt ℝ ω (fun y : ℝ × Mat I => field s v B j y.1 (L y) k) x := by
  apply ContDiffAt.sum
  intro i _
  refine contDiffAt_const.mul (smooth_entry (u:=fun y : ℝ × Mat I => (y.1^2 • s.gram j) i + L y i)
    ?_ s.es he s.tied (B i k) s.δ k)
  intro l
  simp only [Matrix.smul_apply,Pi.add_apply,smul_eq_mul]
  exact ((contDiffAt_fst.pow 2).mul contDiffAt_const).add (hl i l)

omit [Fintype A] [Fintype C] in
theorem analytic_aux (he : ∀ e ∈ s.es, 0 < e) (u : C × A) (h : ℝ) :
    AnalyticAt ℝ (aux s v B u) (h,0) := by
  let z (y : ℝ × Mat I) (i : I) :=
    field s v B u.1 y.1 y.2 i + (y.1-1)*field s v B u.1 y.1 0 i
  have hz (i : I) : ContDiffAt ℝ ω (fun y => z y i) (h,0) :=
    (smooth_field s v B he Prod.snd _ (by intros; fun_prop) u.1 i).add
      ((contDiffAt_fst.sub contDiffAt_const).mul
        (smooth_field s v B he (fun _ => 0) _ (by intros; exact contDiffAt_const) u.1 i))
  exact (smooth_mass s (z:=z) hz u.1 u.2).analyticAt

omit [Fintype C] in
theorem analytic_output [DecidableEq I] (hs : valid s) (u : C × Option A) (h : ℝ) :
    AnalyticAt ℝ (output s v B u) (h,0) := by
  obtain ⟨ha,hb,hm,_,he,_⟩ := hs
  let z (y : ℝ × Mat I) (i : I) := y.1 * field s v B u.1 y.1 y.2 i
  let p (y : ℝ × Mat I) := mass s.coord (s.rot u.1) (s.rep u.1) (z y)
  let g (y : ℝ × Mat I) := hidden (s.zeros u.1) (s.residual u.1) (p y)
  have hz (i : I) : ContDiffAt ℝ ω (fun y => z y i) (h,0) :=
    contDiffAt_fst.mul (smooth_field s v B he Prod.snd _ (by intros; fun_prop) u.1 i)
  have hp := smooth_mass s (z:=z) hz u.1
  have hw : 0 < total (s.zeros u.1) (p (h,0)) :=
    add_pos_of_pos_of_nonneg (hm _) (sum_nonneg fun i _ => (positive _ _ _ _ i).le)
  have hg (i : A) : ContDiffAt ℝ ω (fun y => g y i) (h,0) :=
    contDiffAt_const.add ((hp i).div (contDiffAt_const.add
      (ContDiffAt.sum (s:=univ) fun l _ => hp l)) hw.ne')
  have pos : 0 < s.a * (∑ i, g (h,0) i ^ 2) + s.b := by positivity
  have hd : ContDiffAt ℝ ω (fun y => scale s.a s.b (g y)) (h,0) :=
    ((contDiffAt_const.mul (ContDiffAt.sum (s:=univ) (fun i _ => (hg i).pow 2))).add
      contDiffAt_const).sqrt pos.ne'
  have hy (l : Option A) : ContDiffAt ℝ ω (fun y => raw s.a s.b (g y) l) (h,0) := by
    cases l with
    | none => exact contDiffAt_const
    | some i => exact (hg i).div hd (Real.sqrt_pos.mpr pos).ne'
  exact (smooth_mean (u:=fun y => raw s.a s.b (g y)) hy u.2).analyticAt

end PLDR.Metric.Reuse
