module

public import Proofs.ReuseEmbed

/-! Joint real analyticity of the decoder with shared projections. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible
open scoped Matrix.Norms.Elementwise ContDiff

variable {I A C : Type} {M : ℕ} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] (r : Layout I A C) (p : Floors)

omit [DecidableEq I] [DecidableEq A] in
theorem smooth_D {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : X → Option A → I → ℝ} {x : X}
    (hq : ∀ k i, ContDiffAt ℝ ω (fun y => Q y k i) x) (j : C) (i l : I) :
    ContDiffAt ℝ ω (fun y => gram r (Q y) j i l) x := by
  have rot (U : Mat I) (k : Option A) :=
    smooth_multiply (A:=fun _ => U) (by intros; exact contDiffAt_const) (u:=fun y => Q y k) (hq k)
  simp only [gram,Matrix.add_apply,Matrix.sum_apply,vecMulVec_apply]
  apply ContDiffAt.add
  · exact ContDiffAt.sum fun k _ => (rot _ _ i).mul (rot _ _ l)
  apply ContDiffAt.sum
  intro k _
  refine ((rot _ _ i).mul (rot _ _ l)).add ?_
  cases h : r.repeated j k
  · simp only [Bool.false_eq_true,ite_false]
    exact contDiffAt_const
  · simp only [ite_true,vecMulVec_apply]
    have a := smooth_multiply (A:=fun _ => (r.relative j)ᵀ) (by intros; exact contDiffAt_const)
      (u:=fun y => r.firstRot k *ᵥ Q y (some k)) (rot _ _)
    exact (a i).mul (a l)

set_option maxHeartbeats 1200000 in
theorem native_analytic (hr : r.valid) (hp : p.valid) (B : I → I → Bool)
    (u : C × Option A) (x : Params I A M) :
    AnalyticAt ℝ (native r p M B u) (x,0) := by
  let X := Params I A M × Mat I
  let w : X := (x,0)
  let j := u.1
  have e (i k) : ContDiffAt ℝ ω (fun y : X => y.1.1 i k) w := by fun_prop
  have a (k) := smooth_stack (u:=fun y : X => y.1.1ᵀ k) (fun i => e i k) p.before hp.1
  have q (k : Option A) (i : I) : ContDiffAt ℝ ω (fun y : X => query p y.1 k i) w := by
    cases k with
    | none => simp only [query,Option.elim_none]; fun_prop
    | some k =>
      simp only [query,Option.elim_some,Pi.add_apply]
      exact (smooth_multiply (A:=fun y : X => y.1.2.1) (by intros; fun_prop)
        (u:=fun y => state p y.1 k) (a k) i).add (by fun_prop)
  have d := smooth_D r (Q:=fun y : X => query p y.1) q j
  have z := smooth_multiply (A:=fun _ => lastRot r j) (by intros; exact contDiffAt_const)
    (u:=fun y : X => query p y.1 (r.endpoint j)) (q _)
  let F (y : X) := score r p B y.1 y.2 j
  have sc (k) : ContDiffAt ℝ ω (fun y => F y k) w := by
    apply ContDiffAt.mul contDiffAt_const
    apply ContDiffAt.sum
    intro i _
    exact (z i).mul (smooth_entry (u:=fun y : X => gram r (query p y.1) j i + y.2 i)
      (fun l => (d i l).add (by change ContDiffAt ℝ ω (fun y : Params I A M × Mat I => y.2 i l) (x,0); fun_prop)) p.metric hp.2.2.1 p.tied _ p.δ k)
  have rot := smooth_multiply (A:=fun _ => r.relative j)
    (by intros; exact contDiffAt_const) (u:=F) sc
  have k (i : A) (l : I) : ContDiffAt ℝ ω (fun y : X => key r p y.1 i l) w := by
    have a' := smooth_multiply (A:=fun y : X => y.1.2.2.2.1) (by intros; fun_prop)
      (u:=fun y => state p y.1 i) (a i)
    exact smooth_multiply (A:=fun _ => r.firstRot i) (by intros; exact contDiffAt_const)
      (u:=fun y : X => y.1.2.2.2.1 *ᵥ state p y.1 i) a' l
  let W (y : X) := weights r p y.1 j (F y)
  have wi (i : A) : ContDiffAt ℝ ω (fun y => W y i) w := by
    unfold W weights
    have t := (ContDiffAt.sum (s:=univ) fun l _ => (k i l).mul (sc l)).exp
    cases h : r.repeated j i
    · simp only [Bool.false_eq_true,ite_false,add_zero]; exact t
    · simp only [ite_true]
      exact t.add (ContDiffAt.sum (s:=univ) fun l _ => (k i l).mul (rot l)).exp
  have pos : 0 < total (r.padding j) (W w) := by
    apply add_pos_of_pos_of_nonneg (by exact_mod_cast hr.2.2.2.1 j)
    apply sum_nonneg
    intro i _
    unfold W weights
    split <;> positivity
  have vv (i : A) := smooth_multiply (A:=fun y : X => y.1.2.2.2.2)
    (by intros; fun_prop) (u:=fun y => state p y.1 i) (a i)
  let g (y : X) := mix r p y.1 j (W y)
  have hg (i : A) : ContDiffAt ℝ ω (fun y => g y i) w :=
    contDiffAt_const.add ((ContDiffAt.sum (s:=univ) fun l _ => (wi l).mul (vv l i)).div
      (contDiffAt_const.add (ContDiffAt.sum (s:=univ) fun l _ => wi l)) pos.ne')
  let out (y : X) := unitGain p.f (unitGain p.e (y.1.1 *ᵥ g y))
  have t := smooth_multiply (A:=fun y : X => y.1.1) e (u:=g) hg
  have h := smooth_normal (u:=fun y : X => y.1.1 *ᵥ g y) t p.e hp.2.2.2.1
  have h' := smooth_normal (u:=fun y : X => unitGain p.e (y.1.1 *ᵥ g y)) h p.f hp.2.2.2.2.1
  have val := smooth_multiply (A:=fun y : X => y.1.1ᵀ) (fun i k => e k i) (u:=out) h'
  have l (k) : ContDiffAt ℝ ω (fun y : X => scatter (y.1.1ᵀ *ᵥ out y) k) w := by
    cases k with
    | none => exact contDiffAt_const
    | some i => exact val i
  exact (smooth_mean (u:=fun y : X => scatter (y.1.1ᵀ *ᵥ out y)) l u.2).analyticAt

end PLDR.Metric.Reuse
