module
public import Proofs.Regular

/-! A finite set of real coordinates for all displayed weights. The
additional parameter space carries any internal branch parameters.
Inactive indices outside the two floor lists are fixed. The first
metric layer is a normalization. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Network
open Matrix Wires Reuse
open scoped Matrix.Norms.Elementwise ContDiff

inductive Cell (I H : Type)
  | out (i : I) (k : H)
  | bias (i : I)
  | gain (i : I)
  | shift (i : I)
deriving Fintype

inductive Coord (I O H : Type) (M : ℕ) (p : Floors)
  | embed (s : O) (i : Fin M)
  | prior (a : Fin p.before.length) (u : Cell (Fin M) H)
  | qkv (a : Fin 3) (i : I) (k : Option (Fin M))
  | metric (a : Fin p.metric.length) (u : Cell I H)
  | shift (i : I)
  | op (a : Fin 5) (i j : I)
  | project (i : Fin M) (j : I)
  | other (u : Cell (Fin M) H)
  | feed (u : Cell (Fin M) H)
  | readout (s : O) (i : Fin M)
deriving Fintype

variable {I O H C T Ξ : Type} {M : ℕ} {p : Floors}

def layerOf (x : Cell I H → ℝ) : Residual I H where
  out := Matrix.of fun i j => x (.out i j)
  bias i := x (.bias i)
  gain i := x (.gain i)
  shift i := x (.shift i)

def weights (p : Floors) (x : Coord I O H M p → ℝ) : Weights I O H M where
  embedding s i := x (.embed s i)
  before a := if h : a < p.before.length then layerOf (fun u => x (.prior ⟨a,h⟩ u))
    else scaled M p.before a
  query := Matrix.of fun i k => x (.qkv 0 i (some k))
  key := Matrix.of fun i k => x (.qkv 1 i (some k))
  value := Matrix.of fun i k => x (.qkv 2 i (some k))
  qb i := x (.qkv 0 i none)
  kb i := x (.qkv 1 i none)
  vb i := x (.qkv 2 i none)
  metric a := if h : a < p.metric.length then
    let r := layerOf (fun u => x (.metric ⟨a,h⟩ u))
    if a = 0 then {r with out := 0, bias := 0} else r
    else neutral
  finalShift i := x (.shift i)
  W := Matrix.of fun i j => x (.op 0 i j)
  bW := if p.tied then 0 else Matrix.of fun i j => x (.op 1 i j)
  powers := Matrix.of fun i j => x (.op 2 i j)
  a := Matrix.of fun i j => x (.op 3 i j)
  ba := if p.tied then 0 else Matrix.of fun i j => x (.op 4 i j)
  project := Matrix.of fun i j => x (.project i j)
  other := layerOf fun u => x (.other u)
  feed := layerOf fun u => x (.feed u)
  readout s i := if p.tied then x (.embed s i) else x (.readout s i)

abbrev Parameters (I O H Ξ : Type) (M : ℕ) (p : Floors) :=
  (Coord I O H M p → ℝ) × Ξ

def independent (p : Floors) (u : Parameters I O H Ξ M p) := weights p u.1

/-- Two complete SwiGLU blocks. The second output matrix and its bias
belong to the residual layer. The middle matrix maps back to width I. -/
abbrev Aff (I H : Type) := (H → I → ℝ) × (H → ℝ)
abbrev Gate (I H : Type) := Aff I H × Aff I H
abbrev Double (I H : Type) := Gate I H × Aff H I × Gate I H

def linearPart [Fintype I] (a : Aff I H) (v : I → ℝ) (k : H) :=
  (∑ i, a.1 k i * v i) + a.2 k

def gated [Fintype I] (a : Gate I H) (v : I → ℝ) (k : H) :=
  let z := linearPart a.1 v k
  (z / (1 + Real.exp (-z))) * linearPart a.2 v k

def doubleGate [Fintype I] [Fintype H] (a : Double I H) (v : I → ℝ) :=
  gated a.2.2 (linearPart a.2.1 (gated a.1 v))

abbrev Internal (I H Ξ : Type) (M : ℕ) (p : Floors) :=
  (Fin p.metric.length → Double I H) × Gate (Fin M) H × Ξ

abbrev Train (I O H Ξ : Type) (M : ℕ) (p : Floors) :=
  Parameters I O H (Internal I H Ξ M p) M p

def branches [Fintype I] [Fintype H] (p : Floors)
    (prior : Train I O H Ξ M p → C → T → ℕ → (Fin M → ℝ) → H → ℝ)
    (other : Train I O H Ξ M p → C → H → ℝ) (x : Train I O H Ξ M p) :
    Branches I C T H M where
  before := prior x
  metric n := if h : n < p.metric.length then doubleGate (x.2.1 ⟨n,h⟩) else 0
  other := other x
  feed := gated x.2.2.1

/-- Finite scalar computations used before the final projection of
an earlier or parallel branch. Continuous linear maps include all
weight and hidden-coordinate projections. -/
inductive Built {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (X → ℝ) → Prop
  | constant (c : ℝ) : Built (fun _ => c)
  | linear (f : X →L[ℝ] ℝ) : Built (fun x => f x)
  | add {f g : X → ℝ} : Built f → Built g → Built (fun x => f x + g x)
  | mul {f g : X → ℝ} : Built f → Built g → Built (fun x => f x * g x)
  | sum {J : Type} (s : Finset J) (f : J → X → ℝ) :
      (∀ i ∈ s, Built (f i)) → Built (fun x => ∑ i ∈ s, f i x)
  | exp {f : X → ℝ} : Built f → Built (fun x => Real.exp (f x))
  | log {f : X → ℝ} : Built f → (∀ x, 0 < f x) → Built (fun x => Real.log (f x))
  | inv {f : X → ℝ} : Built f → (∀ x, 0 < f x) → Built (fun x => (f x)⁻¹)
  | sqrt {f : X → ℝ} : Built f → (∀ x, 0 < f x) → Built (fun x => Real.sqrt (f x))

theorem Built.smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (h : Built f) : ContDiff ℝ ω f := by
  induction h with
  | constant _ => exact contDiff_const
  | linear f => exact f.contDiff
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | sum s f _ a => exact ContDiff.sum a
  | exp _ a => exact a.exp
  | log _ p a => exact a.log fun x => (p x).ne'
  | inv _ p a => exact a.inv fun x => (p x).ne'
  | sqrt _ p a => exact a.sqrt fun x => (p x).ne'

variable [Fintype I] [Fintype O] [Fintype H] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]

def smoothBranches (p : Floors)
    (F : Parameters I O H Ξ M p → Branches I C T H M) : Prop :=
  (∀ j u n i, ContDiff ℝ ω fun y : Parameters I O H Ξ M p × (Fin M → ℝ) =>
    (F y.1).before j u n y.2 i) ∧
  (∀ n i, ContDiff ℝ ω fun y : Parameters I O H Ξ M p × (I → ℝ) =>
    (F y.1).metric n y.2 i) ∧
  (∀ j i, ContDiff ℝ ω fun t => (F t).other j i) ∧
  (∀ i, ContDiff ℝ ω fun y : Parameters I O H Ξ M p × (Fin M → ℝ) =>
    (F y.1).feed y.2 i)

def cells (r : Residual I H) : Cell I H → ℝ
  | .out i j => r.out i j
  | .bias i => r.bias i
  | .gain i => r.gain i
  | .shift i => r.shift i

def encode (p : Floors) (w : Weights I O H M) : Coord I O H M p → ℝ
  | .embed s i => w.embedding s i
  | .prior a u => cells (w.before a.val) u
  | .qkv a i (some k) => if a = 0 then w.query i k else if a = 1 then w.key i k else w.value i k
  | .qkv a i none => if a = 0 then w.qb i else if a = 1 then w.kb i else w.vb i
  | .metric a u => cells (w.metric a.val) u
  | .shift i => w.finalShift i
  | .op a i j => if a = 0 then w.W i j else if a = 1 then w.bW i j else
      if a = 2 then w.powers i j else if a = 3 then w.a i j else w.ba i j
  | .project i j => w.project i j
  | .other u => cells w.other u
  | .feed u => cells w.feed u
  | .readout s i => w.readout s i

omit [Fintype I] [Fintype O] [Fintype H] [NormedSpace ℝ Ξ] in
theorem realize_settings [DecidableEq I] (p : Floors) :
    free p (independent (I:=I) (O:=O) (H:=H) (M:=M) (Ξ:=Ξ) p) := by
  intro B E Q K V q U
  refine ⟨(encode p (setting p B E Q K V q U),0),?_⟩
  cases ht : p.tied <;>
    simp [independent,weights,setting,ht,layerOf,encode,cells,scaled,neutral,Matrix.of,funext_iff]
  all_goals repeat' first | rfl | apply And.intro | intro x | split_ifs

theorem regular_of_branches (p : Floors)
    (F : Parameters I O H Ξ M p → Branches I C T H M) (h : smoothBranches p F) :
    Regular (independent p) F := by
  have ev (i : Coord I O H M p) : ContDiff ℝ ω (fun x : Parameters I O H Ξ M p => x.1 i) :=
    by fun_prop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  all_goals
    try intro i
    simp only [independent, weights, Matrix.of_apply]
    try split_ifs
  all_goals
    try unfold RegularLayer
    try simp only [layerOf,Matrix.of_apply]
    repeat' first | exact ev _ | exact contDiff_const | apply And.intro | intro x

omit [Fintype I] [Fintype O] [Fintype H] [NormedSpace ℝ Ξ] [NormedAddCommGroup Ξ] in
theorem first_out (p : Floors) (x : Parameters I O H Ξ M p) :
    ((independent p x).metric 0).out = 0 := by
  simp [independent,weights]
  split <;> rfl

section Gates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [Fintype H] in
theorem aff_reg {a : X → Aff I H} {v : X → I → ℝ}
    (ha : ∀ k i, ContDiff ℝ ω fun x => (a x).1 k i)
    (hb : ∀ k, ContDiff ℝ ω fun x => (a x).2 k)
    (hv : ∀ i, ContDiff ℝ ω fun x => v x i) (k : H) :
    ContDiff ℝ ω (fun x => linearPart (a x) (v x) k) :=
  (ContDiff.sum (s:=Finset.univ) fun i _ => (ha k i).mul (hv i)).add (hb k)

theorem gate_reg {a : X → Gate I H} {v : X → I → ℝ}
    (ha : ContDiff ℝ ω a)
    (hv : ∀ i, ContDiff ℝ ω fun x => v x i) (k : H) :
    ContDiff ℝ ω (fun x => gated (a x) (v x) k) := by
  have left := aff_reg (a:=fun x => (a x).1) (by intros; fun_prop) (by intros; fun_prop) hv k
  have right := aff_reg (a:=fun x => (a x).2) (by intros; fun_prop) (by intros; fun_prop) hv k
  exact (left.div (contDiff_const.add left.neg.exp) (fun x => by positivity)).mul right

theorem double_reg {a : X → Double I H} {v : X → I → ℝ}
    (ha : ContDiff ℝ ω a)
    (hv : ∀ i, ContDiff ℝ ω fun x => v x i) (k : H) :
    ContDiff ℝ ω (fun x => doubleGate (a x) (v x) k) := by
  apply gate_reg (a:=fun x => (a x).2.2) (v:=fun x =>
    linearPart (a x).2.1 (gated (a x).1 (v x))) ha.snd.snd _ k
  exact fun i => aff_reg (a:=fun x => (a x).2.1) (v:=fun x => gated (a x).1 (v x))
    (by intros; fun_prop) (by intros; fun_prop) (gate_reg ha.fst hv) i

end Gates

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1600000 in
theorem trainable {I O H C T Ξ : Type} {M : ℕ}
    [Fintype I] [DecidableEq I] [Fintype O] [Fintype H]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (p : Floors) (prior : Train I O H Ξ M p → C → T → ℕ → (Fin M → ℝ) → H → ℝ)
    (other : Train I O H Ξ M p → C → H → ℝ)
    (hb : ∀ j u n i, Built fun y : Train I O H Ξ M p × (Fin M → ℝ) =>
      prior y.1 j u n y.2 i)
    (ho : ∀ j i, Built fun t => other t j i) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    free p W ∧ Regular W (branches p prior other) ∧
    ∀ x, ((W x).metric 0).out = 0 := by
  refine ⟨realize_settings p,regular_of_branches p _ ?_,first_out p⟩
  refine ⟨fun j u n i => (hb j u n i).smooth,?_,fun j i => (ho j i).smooth,?_⟩
  · intro n i
    by_cases e : n < p.metric.length
    · simp only [branches,dite_eq_left e]
      exact double_reg (a:=fun y : Train I O H Ξ M p × (I → ℝ) => y.1.2.1 ⟨n,e⟩)
        (v:=Prod.snd) (by fun_prop) (by intros; fun_prop) i
    · simp only [branches,dite_eq_right e]
      exact contDiff_const
  · intro i
    exact gate_reg (a:=fun y : Train I O H Ξ M p × (Fin M → ℝ) => y.1.2.2.1)
      (v:=Prod.snd) (by fun_prop) (by intros; fun_prop) i

end PLDR.Metric.Network
