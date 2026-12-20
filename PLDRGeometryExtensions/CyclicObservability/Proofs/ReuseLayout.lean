module

public import Proofs.ReusePanels

/-! Shared projections for a repeated-symbol panel. The relative rotation
acts on the score vector. Its transpose takes a first-occurrence key
or query to the corresponding second occurrence. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible
open scoped Matrix.Norms.Elementwise

structure Layout (I A C : Type) where
  endpoint : C → Option A
  firstRot : A → Mat I
  relative : C → Mat I
  repeated : C → A → Bool
  padding : C → ℕ
  zeroRot : C → ℕ → Mat I

structure Floors where
  before : List ℝ
  metric : List ℝ
  e : ℝ
  f : ℝ
  δ : ℝ
  tied : Bool

def Floors.valid (p : Floors) : Prop :=
  (∀ e ∈ p.before, 0 < e) ∧ p.metric ≠ [] ∧ (∀ e ∈ p.metric, 0 < e) ∧
  0 < p.e ∧ 0 < p.f ∧ 0 < p.δ

variable {I A C : Type} {M : ℕ} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] (r : Layout I A C) (p : Floors)

def Layout.valid : Prop :=
  (∀ i, r.firstRot i * (r.firstRot i)ᵀ = 1) ∧
  (∀ j, (r.relative j)ᵀ * r.relative j = 1) ∧
  (∀ j (z : I → ℝ), r.relative j *ᵥ z = -z → z = 0) ∧
  (∀ j, 0 < r.padding j) ∧
  (∀ j, r.zeroRot j 0 * (r.zeroRot j 0)ᵀ = 1) ∧
  (∀ j i, r.endpoint j = some i → r.repeated j i = true) ∧
  Function.Injective r.endpoint

def lastRot (j : C) : Mat I :=
  Option.elim (r.endpoint j) (r.zeroRot j 0) (fun i => (r.relative j)ᵀ * r.firstRot i)

def skip (j : C) (i : A) : ℝ := if r.endpoint j = some i then 1 else 0

def gram (Q : Option A → I → ℝ) (j : C) :=
  let g (x : I → ℝ) := vecMulVec x x
  (∑ k ∈ range (r.padding j), g (r.zeroRot j k *ᵥ Q none)) +
  ∑ i, (g (r.firstRot i *ᵥ Q (some i)) +
    if r.repeated j i then g ((r.relative j)ᵀ *ᵥ r.firstRot i *ᵥ Q (some i)) else 0)

def setup (m : ℕ) (ι : A → I) (Q : Option A → I → ℝ) : Setup I A C :=
  ⟨ι,r.relative,r.repeated,skip r,fun j => r.padding j,gram r Q,
    (1+p.f)/m,p.e*p.f,p.metric,p.tied,p.δ⟩

abbrev Params (I A : Type) (m : ℕ) := Matrix (Fin m) A ℝ × Matrix I (Fin m) ℝ ×
  (I → ℝ) × Matrix I (Fin m) ℝ × Matrix A (Fin m) ℝ

def state (P : Params I A M) (i : A) := stack p.before (P.1ᵀ i)
def query (P : Params I A M) (u : Option A) : I → ℝ :=
  Option.elim u P.2.2.1 (fun i => P.2.1 *ᵥ state p P i + P.2.2.1)

def key (P : Params I A M) (i : A) := r.firstRot i *ᵥ P.2.2.2.1 *ᵥ state p P i
def value (P : Params I A M) (i : A) := P.2.2.2.2 *ᵥ state p P i

def score (B : I → I → Bool) (P : Params I A M) (L : Mat I) (j : C) (k : I) :=
  (1 / Real.sqrt (Fintype.card I)) * ∑ i,
    (lastRot r j *ᵥ query p P (r.endpoint j)) i *
    entry p.metric p.tied (B i k) p.δ k (gram r (query p P) j i + L i)

def weights (P : Params I A M) (j : C) (z : I → ℝ) (i : A) :=
  Real.exp (key r p P i ⬝ᵥ z) +
  if r.repeated j i then Real.exp (key r p P i ⬝ᵥ (r.relative j *ᵥ z)) else 0

def mix (P : Params I A M) (j : C) (u : A → ℝ) (i : A) :=
  skip r j i + (∑ k, u k * value p P k i) / total (r.padding j) u

def scatter (v : A → ℝ) (i : Option A) : ℝ := Option.elim i 0 v

def read (E : Matrix (Fin M) A ℝ) (x : A → ℝ) :=
  removeMean (scatter (Eᵀ *ᵥ unitGain p.f (unitGain p.e (E *ᵥ x))))

def native (m : ℕ) (B : I → I → Bool) (u : C × Option A) (y : Params I A m × Mat I) :=
  let z := score r p B y.1 y.2 u.1
  let w := weights r p y.1 u.1 z
  read p y.1.1 (mix r p y.1 u.1 w) u.2

omit [DecidableEq A] [Fintype A] in
theorem last_orth (hr : r.valid) (j : C) : lastRot r j * (lastRot r j)ᵀ = 1 := by
  unfold lastRot
  cases r.endpoint j <;> simp only [Option.elim_none,Option.elim_some]
  · exact hr.2.2.2.2.1 j
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (r.firstRot _),
      hr.1,one_mul,hr.2.1]

omit [DecidableEq I] [Fintype I] in
theorem read_eq (hp : p.valid) (hm : 0 < M) (E : Matrix (Fin M) A ℝ)
    (ho : Eᵀ * E = 1) (hc : ∀ k, ∑ i, E i k = 0) (x : A → ℝ) :
    read p E x = removeMean (raw ((1+p.f)/M) (p.e*p.f) x) := by
  let V := (∑ i, x i ^ 2) / (M:ℝ)
  let g := Real.sqrt (V + p.e)
  let k := Real.sqrt (V/g^2 + p.f)
  have he := hp.2.2.2.1
  have hf := hp.2.2.2.2.1
  have hv : 0 ≤ V := by unfold V; positivity
  have hg : 0 < g := by unfold g; positivity
  have hk : 0 < k := by unfold k; positivity
  have h2 : (∑ i, (x i / g)^2) / M = V/g^2 := by
    simp only [div_pow,← Finset.sum_div]
    rw [div_right_comm]
  have hd : g*k = scale ((1+p.f)/M) (p.e*p.f) x := by
    unfold scale
    rw [← Real.sqrt_sq (show 0 ≤ g*k by positivity)]
    congr 1
    rw [mul_pow,show k^2 = V/g^2+p.f from Real.sq_sqrt (by positivity)]
    rw [mul_add,mul_div_cancel₀ V (by positivity : g^2 ≠ 0)]
    rw [show g^2 = V+p.e from Real.sq_sqrt (by positivity)]
    unfold V
    ring
  unfold read
  rw [centered_norm E ho hc,centered_norm E ho hc,mulVec_mulVec,ho,one_mulVec]
  congr 1
  funext u
  cases u with
  | none => rfl
  | some i =>
    change x i/g/Real.sqrt ((∑ j, (x j/g)^2)/M+p.f) = x i/scale _ _ _
    rw [h2,div_div,← hd]

end PLDR.Metric.Reuse
