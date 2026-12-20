module
public import Mathlib
@[expose] public section
noncomputable section
open Matrix
/-! The columns represent all symmetric entries via unordered pairs.
A scalar in slot none records the mean constraint E L E = 0. The
remaining coordinates are cyclic power moments of L (1-E), with
E the averaging matrix. A compressed analytic limit is an explicit
hypothesis. The later targets include a specific cyclic decoder. -/

namespace PLDR.Wires
abbrev Mat (I : Type) := Matrix I I ℝ
def average (I : Type) [Fintype I] : Mat I := Matrix.of fun _ _ => 1 / (Fintype.card I : ℝ)
end PLDR.Wires

namespace PLDR.Panel
open PLDR.Wires
variable {t d : ℕ} [NeZero d]
def pick (a : ZMod d) (j : Fin (t+1)) : ZMod d := a + ((j.val + 1 : ℕ) : ZMod d)
def moment (x : ZMod d → ℝ) (R : Mat (ZMod d)) (a : ZMod d) (p : Fin (t+1)) : ℝ :=
  ∑ j : Fin (t+1), R (pick a j) a * x (pick a j) ^ p.val
abbrev Coords (d : ℕ) := Sym2 (ZMod d)
abbrev Outputs (d k : ℕ) := Option (ZMod d × Fin k)
def expand (z : Coords d → ℝ) : Mat (ZMod d) := Matrix.of fun i j => z s(i,j)
/-- The auxiliary mean coordinate vanishes on the visible space. The other coordinates are cyclic moments. -/
def samples (x : ZMod d → ℝ) (z : Coords d → ℝ) : Outputs d (d/2+1) → ℝ
  | none => (average (ZMod d) * expand z * average (ZMod d)) 0 0
  | some (a,p) => moment x (expand z * (1 - average (ZMod d))) a p
def cyclic (x : ZMod d → ℝ) : Matrix (Outputs d (d/2+1)) (Coords d) ℝ :=
  Matrix.of fun i j => samples x (Pi.single j 1) i
end PLDR.Panel
open PLDR.Wires PLDR.Panel Filter Topology
open scoped Matrix.Norms.Elementwise

namespace PLDR.Visible
section
variable {I : Type} [Fintype I] [DecidableEq I]
/-- Symmetric perturbations whose grand mean is zero. -/
def space (I : Type) [Fintype I] : Submodule ℝ (Mat I) where
  carrier := {L | Lᵀ = L ∧ average I * L * average I = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨a,b⟩ ⟨c,d⟩
    simp [transpose_add,a,c,Matrix.mul_add,Matrix.add_mul,b,d]
  smul_mem' := by
    rintro t M ⟨a,b⟩
    simp [transpose_smul,a,Matrix.mul_smul,Matrix.smul_mul,b]
def symPart (M : Mat I) : Mat I := (2:ℝ)⁻¹ • (M + Mᵀ)
/-- Symmetrize and remove the constant matrix component. -/
def project (M : Mat I) : Mat I := symPart M - average I * symPart M * average I
end
def centered {B I : Type} [Fintype B] [Fintype I] [DecidableEq I]
    (X Y : Matrix B I ℝ) : Mat I := symPart (Xᵀ * Y) * (1-average I)
def response {B I F : Type} [Fintype B] [Fintype I] [AddCommGroup F] [Module ℝ F]
    (J : Mat I →ₗ[ℝ] F) (X Y : Matrix B I ℝ) : F := J (project (Xᵀ * Y))
def restricts {B I F G : Type} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (U : Matrix B I ℝ → Matrix B I ℝ → F) (V : Matrix B I ℝ → Matrix B I ℝ → G) : Prop :=
  ∃ (A D : Matrix B I ℝ →ₗ[ℝ] Matrix B I ℝ) (L : F →ₗ[ℝ] G), ∀ X Y, L (U (A X) (D Y)) = V X Y
abbrev OutputPower (F : Type) [AddCommGroup F] [Module ℝ F] (N : ℕ) := PiTensorProduct ℝ (fun _ : Fin N => F)
abbrev Word (B I : Type) (N : ℕ) := Fin N → B × I
def coefficients {B I F : Type} [DecidableEq B] [DecidableEq I] [AddCommGroup F] [Module ℝ F]
    (U : Matrix B I ℝ → Matrix B I ℝ → F) (N : ℕ) (x y : Word B I N) : OutputPower F N :=
  PiTensorProduct.tprod ℝ (fun i => U (Matrix.single (x i).1 (x i).2 1)
    (Matrix.single (y i).1 (y i).2 1))
def wire {B I F : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    [AddCommGroup F] [Module ℝ F] (U : Matrix B I ℝ → Matrix B I ℝ → F) (N m : ℕ) : Prop :=
  let W := Word B I N
  ∃ (A : Fin m → Mat W) (D : Mat W)
    (L : Fin m → OutputPower F N →ₗ[ℝ] OutputPower (Mat I) N),
    ∀ u v : W, (∑ j, ∑ x, ∑ y, (A j u x * D v y) • L j (coefficients U N x y)) =
      coefficients (fun X Y : Matrix B I ℝ => Xᵀ * Y) N u v
def keys {I : Type} [Fintype I] [DecidableEq I] (R : Mat I) (rep : I → Bool) : Mat I :=
  Matrix.of fun i j => if rep j then ((1 : Mat I) i j + R i j)/(1+1) else (1 : Mat I) i j
def radial {T : Type} [Fintype T] (e : ℝ) (x z : T → ℝ) : T → ℝ := z - ((x ⬝ᵥ z) / (x ⬝ᵥ x + e)) • x
end PLDR.Visible

namespace PLDR.Narrow
abbrev Feature (q : ℕ) := Option (ZMod q)
abbrev Reads (q : ℕ) := Option (ZMod q × Option (Fin (q/2+1)))
variable {q : ℕ} [NeZero q]
def window (a : ZMod q) (j : Fin (q/2+1)) := a + (j.val : ZMod q)
def fill (z : Sym2 (Feature q) → ℝ) : Mat (Feature q) := Matrix.of fun i j => z s(i,j)
def measure (x : ZMod q → ℝ) (z : Sym2 (Feature q) → ℝ) : Reads q → ℝ
  | none => ∑ i, ∑ j, fill z i j
  | some (a,none) => (fill z * (1-average (Feature q))) none (some a)
  | some (a,some p) =>
    ∑ j : Fin (q/2+1), (fill z * (1-average (Feature q))) (some (window a j)) (some a) * x (window a j) ^ p.val
def array (x : ZMod q → ℝ) : Matrix (Reads q) (Sym2 (Feature q)) ℝ :=
  Matrix.of fun i j => measure x (Pi.single j 1) i
end PLDR.Narrow

namespace PLDR.Metric
def removeMean {I : Type} [Fintype I] (x : I → ℝ) (j : I) := x j - (∑ i, x i) / Fintype.card I
def unitGain {I : Type} [Fintype I] (ε : ℝ) (x : I → ℝ) (j : I) :=
  removeMean x j / Real.sqrt ((∑ i, (removeMean x i)^2) / Fintype.card I + ε)
def stack {I : Type} [Fintype I] : List ℝ → (I → ℝ) → (I → ℝ)
  | [], x => x
  | e :: es, x => unitGain e (stack es x)
def gain (es : List ℝ) := (es.map (fun e => (Real.sqrt e)⁻¹)).prod
def activation (z : ℝ) := z^2 / (1 + Real.exp (-z))
def slope := ((1+1) + (1+1+1) * Real.exp (-1)) / (1 + Real.exp (-1))^2
def interaction (tied selected : Bool) (δ z : ℝ) : ℝ :=
  if tied then
    if selected then activation (z+1) + δ else 1
  else
    let b : ℝ := if selected then 1 else 0
    (activation (z+b) + δ) - (activation b + δ)
def entry {I : Type} [Fintype I] (es : List ℝ) (tied selected : Bool) (δ : ℝ)
    (j : I) (x : I → ℝ) := interaction tied selected δ (stack es x j)
def panel {I C W : Type} [Fintype I] (es : List ℝ) (t : Bool) (δ : ℝ)
    (basis : W → Mat I) (constraint : W → ℝ) (col : C → I)
    (probe : C → I → ℝ) (mask : I → I → Bool) (D : ℕ → C → Mat I) (n : ℕ) : Matrix (Option C) W ℝ :=
  Matrix.of fun r w => match r with
  | none => constraint w
  | some j => (∑ i, probe j i * fderiv ℝ (entry es t (mask i (col j)) δ (col j))
      (D n j i) (basis w i)) / (slope * gain es)
variable {d : ℕ} [NeZero d]
def cyclicPanel (es : List ℝ) (t : Bool) (δ : ℝ) (x : ZMod d → ℝ) (D : ℕ → Fin (d/2+1) → Mat (ZMod d)) :=
  panel es t δ (fun w : Coords d => expand (Pi.single w 1)) (fun w => cyclic x none w)
    (fun j : ZMod d × Fin (d/2+1) => j.1) (fun j i => x i ^ j.2.val)
    (fun i a => decide (i ∈ Finset.univ.image (pick (t := d/2) a))) (fun n j => D n j.2)
open PLDR.Narrow
variable {q : ℕ} [NeZero q]
def narrowProbe (x : ZMod q → ℝ) : Option (Fin (q/2+1)) → Feature q → ℝ
  | none, none => 1
  | some p, some i => x i ^ p.val
  | _, _ => 0
def narrowMask : Feature q → Feature q → Bool
  | _, none => false
  | none, some _ => true
  | some i, some a => decide (i ∈ Finset.univ.image (window a))
def anchorPanel (es : List ℝ) (t : Bool) (δ : ℝ) (x : ZMod q → ℝ)
    (D : ℕ → Option (Fin (q/2+1)) → Mat (Feature q)) :=
  panel es t δ (fun w : Sym2 (Feature q) => fill (Pi.single w 1))
    (fun w => array x none w) (fun j : ZMod q × Option (Fin (q/2+1)) => some j.1)
    (fun j => narrowProbe x j.2) narrowMask (fun n j => D n j.2)
end PLDR.Metric

namespace PLDR.Metric.Readout
open PLDR.Visible Finset
variable {I : Type} [Fintype I]
def scores (es : List ℝ) (t : Bool) (δ h : ℝ) (v : I → ℝ)
    (mask : I → I → Bool) (D L : Mat I) (s : ℝ) (j : I) : ℝ :=
  h * ∑ i, v i * entry es t (mask i j) δ j (D i + s • L i)
variable {d : ℕ} [NeZero d]
def pickMask (i a : ZMod d) := decide (i ∈ Finset.univ.image (pick (t := d/2) a))
def scatter {P : Type} (x : I ⊕ P → ℝ) : Option I ⊕ P → ℝ
  | .inl none => 0
  | .inl (some i) => x (.inl i)
  | .inr p => x (.inr p)
abbrev Probe (d : ℕ) := Fin (d/2+1)
abbrev Symbol (d : ℕ) := ZMod d ⊕ Probe d
variable {d M : ℕ} [NeZero d]
def included (t : Bool) (j : Probe d) := if t then Iic j else {j}
def nativeD (t : Bool) (j : Probe d) (Q : Symbol d → ZMod d → ℝ) : Mat (ZMod d) :=
  (∑ i, vecMulVec (Q (.inl i)) (Q (.inl i))) + ∑ p ∈ included t j, vecMulVec (Q (.inr p)) (Q (.inr p))
def nativeScore (es : List ℝ) (t : Bool) (δ : ℝ) (j : Probe d)
    (Q K : Symbol d → ZMod d → ℝ) (L : Mat (ZMod d)) (s : ℝ) (k : Symbol d) :=
  K k ⬝ᵥ scores es t δ (1/Real.sqrt d) (Q (.inr j)) pickMask (nativeD t j Q) L s
def attended (ν : ℕ) (t : Bool) (j : Probe d) (u : Symbol d → ℝ) (V : Symbol d → ZMod d → ℝ) (i : ZMod d) :=
  ((∑ a, Real.exp (u (.inl a)) * V (.inl a) i) + ∑ p ∈ included t j, Real.exp (u (.inr p)) * V (.inr p) i) /
    (ν + (∑ p ∈ included t j, Real.exp (u (.inr p))) + ∑ a, Real.exp (u (.inl a)))
def encode (E : Matrix (Fin M) (Symbol d) ℝ) (bs : List ℝ) (P : Matrix (ZMod d) (Fin M) ℝ)
    (R : Symbol d → Mat (ZMod d)) (u : Symbol d) := R u *ᵥ P *ᵥ stack bs (Eᵀ u)
def decoder (E : Matrix (Fin M) (Symbol d) ℝ) (bs es : List ℝ) (t : Bool)
    (δ e f ρ : ℝ) (ν : ℕ) (R : Symbol d → Mat (ZMod d))
    (Q K V : Matrix (ZMod d) (Fin M) ℝ) (j : Probe d) (L : Mat (ZMod d)) (s : ℝ) :=
  let u := nativeScore es t δ j (encode E bs Q R) (encode E bs K R) L s
  let y := attended ν t j u (encode E bs V (fun _ => 1))
  let v : Symbol d → ℝ := Sum.elim y (Pi.single j ρ)
  removeMean (scatter (Eᵀ *ᵥ unitGain f (unitGain e (E *ᵥ v))))
abbrev Parameters (d M : ℕ) := Matrix (Fin M) (Symbol d) ℝ × Matrix (ZMod d) (Fin M) ℝ ×
    Matrix (ZMod d) (Fin M) ℝ × Matrix (ZMod d) (Fin M) ℝ
abbrev Observed (d : ℕ) := Probe d × (Option (ZMod d) ⊕ Probe d)
def responseFamily (M : ℕ) (bs es : List ℝ) (t : Bool) (δ e f ρ : ℝ) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (w : Observed d) (z : Parameters d M × Mat (ZMod d)) :=
  decoder z.1.1 bs es t δ e f ρ ν R z.1.2.1 z.1.2.2.1 z.1.2.2.2 w.1 z.2 1 w.2
variable {Θ I J : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype I] [Fintype J]
/-- At (θ,0), vary the visible Gram coordinate by L and hold every parameter in θ fixed. -/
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
end PLDR.Metric.Readout
open PLDR.Metric.Readout

namespace PLDR.Visible.Rotary
open Matrix Filter Topology Finset
variable {a d : ℕ}
def phase (freq : ℕ → ℝ) (j : Fin d) := Complex.exp ((freq (j.val/2) : ℂ) * Complex.I)
def nodes (freq : ℕ → ℝ) (j : Fin d) : ℂ :=
  if j.val/2*2+1 < d then
    if j.val%2 = 0 then phase freq j else starRingEnd ℂ (phase freq j)
  else 1
open scoped Matrix.Norms.Elementwise ContDiff
variable {M : ℕ}
def turn (freq : ℕ → ℝ) (n : ℕ) (v : Fin d → ℝ) (j : Fin d) : ℝ :=
  if h : j.val/2*2+1 < d then
    let u : Fin d := ⟨j.val/2*2,Nat.lt_trans (Nat.lt_succ_self _) h⟩
    let w : Fin d := ⟨j.val/2*2+1,h⟩
    let t := (n : ℝ) * freq (j.val/2)
    if j.val%2 = 0 then Real.cos t * v u - Real.sin t * v w
    else Real.sin t * v u + Real.cos t * v w
  else v j
def planes {I : Type} (e : I ≃ Fin d) (freq : ℕ → ℝ) (n : ℕ) : Mat I :=
  Matrix.of fun i j => turn freq n (Pi.single (e j) 1) (e i)
def affine (freq : ℕ → ℝ) (H : Matrix (Fin a) (Fin M) ℝ)
    (p : Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ)) : Matrix (Fin a) (Fin d) ℝ :=
  Matrix.of fun i j => turn freq i.val (fun k => (H*p.1) i k + p.2 k) j
end PLDR.Visible.Rotary

namespace PLDR.Visible.Rotary
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise ContDiff
variable {a d M : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
abbrev Model (Θ : Type) (d M : ℕ) := Θ × Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ)
def earlier (freq : ℕ → ℝ) (H : Model Θ d M → Matrix (Fin a) (Fin M) ℝ)
    (p : Model Θ d M) : Matrix (Fin a) (Fin d) ℝ := affine freq (H p) p.2
def HasFrame (Q : Matrix (Fin a) (Fin d) ℝ) (ν : ℕ) : Prop :=
  ∃ U : Matrix (Fin a) (Fin ν) ℝ, Uᵀ * U = 1 ∧ Qᵀ * U = 0
end PLDR.Visible.Rotary

namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible Narrow
open scoped Matrix.Norms.Elementwise
def total {A : Type} [Fintype A] (m : ℝ) (u : A → ℝ) := m + ∑ i, u i
structure Layout (I A C : Type) where
  endpoint : C → Option A
  firstRot : A → Mat I
  relative : C → Mat I
  repeated : C → A → Bool
  padding : C → ℕ
  zeroRot : C → ℕ → Mat I
/-- Normalization floors, score scale and the choice of tied or separate calls. -/
structure Floors where
  before : List ℝ
  metric : List ℝ
  e : ℝ
  f : ℝ
  δ : ℝ
  tied : Bool
/-- Require positive floors and scale and at least one metric layer. -/
def Floors.valid (p : Floors) : Prop := (∀ e ∈ p.before, 0 < e) ∧ p.metric ≠ [] ∧ (∀ e ∈ p.metric, 0 < e) ∧
  0 < p.e ∧ 0 < p.f ∧ 0 < p.δ
variable {I A C : Type} {M : ℕ} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] (r : Layout I A C) (p : Floors)
def lastRot (j : C) : Mat I := Option.elim (r.endpoint j) (r.zeroRot j 0) (fun i => (r.relative j)ᵀ * r.firstRot i)
def skip (j : C) (i : A) : ℝ := if r.endpoint j = some i then 1 else 0
def gram (Q : Option A → I → ℝ) (j : C) :=
  let g (x : I → ℝ) := vecMulVec x x
  (∑ k ∈ range (r.padding j), g (r.zeroRot j k *ᵥ Q none)) + ∑ i, (g (r.firstRot i *ᵥ Q (some i)) +
    if r.repeated j i then g ((r.relative j)ᵀ *ᵥ r.firstRot i *ᵥ Q (some i)) else 0)
abbrev Params (I A : Type) (m : ℕ) := Matrix (Fin m) A ℝ × Matrix I (Fin m) ℝ ×
  (I → ℝ) × Matrix I (Fin m) ℝ × Matrix A (Fin m) ℝ
def state (P : Params I A M) (i : A) := stack p.before (P.1ᵀ i)
def query (P : Params I A M) (u : Option A) : I → ℝ :=
  Option.elim u P.2.2.1 (fun i => P.2.1 *ᵥ state p P i + P.2.2.1)
def key (P : Params I A M) (i : A) := r.firstRot i *ᵥ P.2.2.2.1 *ᵥ state p P i
def value (P : Params I A M) (i : A) := P.2.2.2.2 *ᵥ state p P i
def score (B : I → I → Bool) (P : Params I A M) (L : Mat I) (j : C) (k : I) :=
  (1 / Real.sqrt (Fintype.card I)) * ∑ i, (lastRot r j *ᵥ query p P (r.endpoint j)) i *
    entry p.metric p.tied (B i k) p.δ k (gram r (query p P) j i + L i)
def weights (P : Params I A M) (j : C) (z : I → ℝ) (i : A) := Real.exp (key r p P i ⬝ᵥ z) +
  if r.repeated j i then Real.exp (key r p P i ⬝ᵥ (r.relative j *ᵥ z)) else 0
def mix (P : Params I A M) (j : C) (u : A → ℝ) (i : A) :=
  skip r j i + (∑ k, u k * value p P k i) / total (r.padding j) u
def scatter (v : A → ℝ) (i : Option A) : ℝ := Option.elim i 0 v
def read (E : Matrix (Fin M) A ℝ) (x : A → ℝ) := removeMean (scatter (Eᵀ *ᵥ unitGain p.f (unitGain p.e (E *ᵥ x))))
def native (m : ℕ) (B : I → I → Bool) (u : C × Option A) (y : Params I A m × Mat I) :=
  let z := score r p B y.1 y.2 u.1
  let w := weights r p y.1 u.1 z
  read p y.1.1 (mix r p y.1 u.1 w) u.2
def full (m : ℕ) (B : I → I → Bool) := {P | Function.Injective (jac (native r p m B) P)}
end PLDR.Metric.Reuse

namespace PLDR.Metric.Reuse
open Matrix Wires Readout Visible Narrow
variable {q d : ℕ} [NeZero q] [NeZero d] {C I : Type} [Fintype I] [DecidableEq I]
def probeAt (q : ℕ) [NeZero q] (b : ℕ) : Option (ZMod q) :=
  if b < q then some (b : ZMod q) else none
def gap (q : ℕ) (t : Bool) (b : ℕ) := if t then q else q-b
def repeats (t : Bool) (b i : ℕ) := if t then decide (i ≤ b) else decide (i=b)
def endPos (q n : ℕ) (t : Bool) (b : ℕ) := n+q+(if t then b else 0)
/-- Build the reuse layout from the prefix length, probe order and positional rotations. -/
def schedule (q n : ℕ) [NeZero q] (t : Bool) (ord : C → ℕ) (R : ℕ → Mat I) :
    Layout I (ZMod q) C where
  endpoint j := probeAt q (ord j)
  firstRot i := R (n+i.val)
  relative j := (R (gap q t (min (ord j) (q-1))))ᵀ
  repeated j i := repeats t (ord j) i.val
  padding j := n + (if ord j=q then 1 else 0)
  zeroRot j k := if ord j=q then
      if k=0 then R (endPos q n t (ord j)) else R (k-1)
    else R k
/-- Orthogonal composition law with no nonzero sign reversal at the required gaps. -/
def rotations (q : ℕ) (R : ℕ → Mat I) : Prop := (∀ b, R b * (R b)ᵀ = 1) ∧ (∀ b k, R (b+k) = R k * R b) ∧
  ∀ k, 1 ≤ k → k ≤ q → ∀ z : I → ℝ, (R k)ᵀ *ᵥ z = -z → z = 0
def anchorOrder : Option (Fin (q/2+1)) → ℕ
  | none => 0
  | some j => j.val+1
def cyclicLayout (d ν : ℕ) [NeZero d] (_hd : 3 ≤ d) (t : Bool) (R : ℕ → Mat (ZMod d)) :=
  schedule d ν t (fun i : Probe d => i.val) R
def anchorLayout (q ν : ℕ) [NeZero q] (_hq : 2 ≤ q) (t : Bool) (R : ℕ → Mat (Feature q)) :=
  schedule q (ν+1) t (anchorOrder (q:=q)) R
end PLDR.Metric.Reuse

namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset Reuse
open scoped Matrix.Norms.Elementwise
structure Residual (I H : Type) where
  out : Matrix I H ℝ
  bias : I → ℝ
  gain : I → ℝ
  shift : I → ℝ
structure Weights (I O H : Type) (M : ℕ) where
  embedding : O → Fin M → ℝ
  before : ℕ → Residual (Fin M) H
  query : Matrix I (Fin M) ℝ
  key : Matrix I (Fin M) ℝ
  value : Matrix I (Fin M) ℝ
  qb : I → ℝ
  kb : I → ℝ
  vb : I → ℝ
  metric : ℕ → Residual I H
  finalShift : I → ℝ
  W : Mat I
  bW : Mat I
  powers : Mat I
  a : Mat I
  ba : Mat I
  project : Matrix (Fin M) I ℝ
  other : Residual (Fin M) H
  feed : Residual (Fin M) H
  readout : O → Fin M → ℝ
structure Branches (I C T H : Type) (M : ℕ) where
  before : C → T → ℕ → (Fin M → ℝ) → H → ℝ
  metric : ℕ → (I → ℝ) → H → ℝ
  other : C → H → ℝ
  feed : (Fin M → ℝ) → H → ℝ
/-- Each call specifies tokens, rotations, an endpoint and a total. The active final head
uses that total for its Gram and for both attention sums. -/
structure Panel (I O C T : Type) where
  token : C → T → O
  rot : C → T → Mat I
  endpoint : C → T
  total : C → (T → ℝ) → ℝ
variable {I O H T C : Type} {M : ℕ}
def neutral : Residual I H := ⟨0,0,fun _ => 1,0⟩
def layer [Fintype I] [Fintype H] (w : Residual I H) (e : ℝ) (x : I → ℝ) (z : H → ℝ) (i : I) :=
  w.gain i * unitGain e (x + w.out *ᵥ z + w.bias) i + w.shift i
def layers [Fintype I] [Fintype H] (w : ℕ → Residual I H) (f : ℕ → (I → ℝ) → H → ℝ) (x : I → ℝ) : List ℝ → I → ℝ
  | [] => x
  | e :: es =>
    let u := layers w f x es
    layer (w es.length) e u (f es.length u)
def scaled (M : ℕ) (es : List ℝ) (n : ℕ) : Residual (Fin M) H :=
  { neutral with gain := fun _ => Real.sqrt (1 / (M:ℝ) + es.reverse[n]?.getD 0) }
def indicator (b : Bool) : ℝ := if b then 1 else 0
def setting [DecidableEq I] (p : Floors) (B : I → I → Bool)
    (E : O → Fin M → ℝ) (Q K V : Matrix I (Fin M) ℝ) (q : I → ℝ) (U : Matrix (Fin M) I ℝ) : Weights I O H M where
  embedding := E
  before := scaled M p.before
  query := Q
  key := K
  value := V
  qb := q
  kb := 0
  vb := 0
  metric := fun _ => neutral
  finalShift := fun _ => indicator p.tied
  W := 1
  bW := if p.tied then 0 else Matrix.of fun i j => indicator (B i j)
  powers := Matrix.of fun i j => if p.tied then indicator (B i j) else 1
  a := 1
  ba := if p.tied then 0 else Matrix.of fun i j => -(activation (indicator (B i j)) + p.δ)
  project := U
  other := neutral
  feed := neutral
  readout := E
variable [Fintype I] [Fintype H] (p : Floors) (w : Weights I O H M) (b : Branches I C T H M)
def learned (D : Mat I) : Mat I := Matrix.of fun i => layers w.metric b.metric (D i) p.metric + w.finalShift
/-- Add the W bias before activation and the positive-base power, then the a bias after a.
Tying zeros both biases and uses embeddings for readout. -/
def operator (D : Mat I) : Mat I :=
  let Z := w.W * learned p w b D + if p.tied then 0 else w.bW
  let P := Matrix.of fun i j => Real.exp (w.powers i j * Real.log (activation (Z i j) + p.δ))
  w.a * P + if p.tied then 0 else w.ba
variable (r : Panel I O C T)
def state (j : C) (u : T) := layers w.before (b.before j u) (w.embedding (r.token j u)) p.before
def query (j : C) (u : T) := r.rot j u *ᵥ (w.query *ᵥ state p w b r j u + w.qb)
def key (j : C) (u : T) := r.rot j u *ᵥ (w.key *ᵥ state p w b r j u + w.kb)
def value (j : C) (u : T) := w.value *ᵥ state p w b r j u + w.vb
def gram (j : C) : Mat I := Matrix.of fun i k => r.total j (fun u => query p w b r j u i * query p w b r j u k)
def score (j : C) (L : Mat I) (k : I) := (1 / Real.sqrt (Fintype.card I)) * ∑ i, query p w b r j (r.endpoint j) i *
    operator p w b (gram p w b r j + L) i k
def mass (j : C) (z : I → ℝ) (u : T) := Real.exp (key p w b r j u ⬝ᵥ z)
def head (j : C) (z : I → ℝ) (i : I) := r.total j (fun u => mass p w b r j z u * value p w b r j u i) /
    r.total j (mass p w b r j z)
def hidden (j : C) (L : Mat I) := state p w b r j (r.endpoint j) + w.project *ᵥ head p w b r j (score p w b r j L)
def suffix (j : C) (x : Fin M → ℝ) :=
  let y := layer w.other p.e x (b.other j)
  layer w.feed p.f y (b.feed y)
def raw (j : C) (L : Mat I) (i : O) :=
  (if p.tied then w.embedding else w.readout) i ⬝ᵥ suffix p w b j (hidden p w b r j L)
variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype O]
def logit (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M) (u : C × O) (y : Θ × Mat I) :=
  removeMean (raw p (W y.1) (F y.1) r u.1 y.2) u.2
/-- The parameterization realizes every weight setting in the witness family.
The other output matrices are disabled in that family. The branch values
remain unrestricted. -/
def free [DecidableEq I] (W : Θ → Weights I O H M) : Prop := ∀ B E Q K V q U, ∃ θ, W θ = setting p B E Q K V q U
end PLDR.Metric.Network

namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset
open scoped Matrix.Norms.Elementwise
abbrev Alphabet (d : ℕ) := Option (ZMod d) ⊕ Probe d
abbrev Position (d : ℕ) := ℕ ⊕ Symbol d
variable {O H Θ : Type} {d M : ℕ} [NeZero d] (p : Reuse.Floors)
  (ι : Alphabet d ↪ O) (ν : ℕ) (R : Symbol d → Mat (ZMod d)) (S : ℕ → Mat (ZMod d))
def name : Symbol d → Alphabet d := Sum.map some id
def distinct : Panel (ZMod d) O (Probe d) (Position d) where
  token _ := Sum.elim (fun _ => ι (.inl none)) (fun k => ι (name k))
  rot _ := Sum.elim S R
  endpoint j := .inr (.inr j)
  total j f := (∑ u ∈ range ν, f (.inl u)) + (∑ i, f (.inr (.inl i))) + ∑ a ∈ included p.tied j, f (.inr (.inr a))
end PLDR.Metric.Network

namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset Reuse
open scoped Matrix.Norms.Elementwise
abbrev Slot (A : Type) := ℕ ⊕ (A × Bool)
variable {I A C H Θ : Type} {M : ℕ} [Fintype I] [Fintype A]
  [DecidableEq I] [DecidableEq A] (r : Layout I A C) (p : Floors)
def repeatPanel : Panel I (Option A) C (Slot A) where
  token _ := Sum.elim (fun _ => none) (fun u => some u.1)
  rot j := Sum.elim (r.zeroRot j) (fun u =>
    if u.2 then (r.relative j)ᵀ * r.firstRot u.1 else r.firstRot u.1)
  endpoint j := Option.elim (r.endpoint j) (.inl 0) (fun i => .inr (i,true))
  total j f := (∑ k ∈ range (r.padding j), f (.inl k)) +
    ∑ i, (f (.inr (i,false)) + if r.repeated j i then f (.inr (i,true)) else 0)
end PLDR.Metric.Network

namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset
open scoped Matrix.Norms.Elementwise ContDiff
variable {X Θ I J H C T O : Type} {M : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
def RegularLayer (w : Θ → Residual I H) : Prop := (∀ i k, ContDiff ℝ ω fun t => (w t).out i k) ∧
  (∀ i, ContDiff ℝ ω fun t => (w t).bias i) ∧ (∀ i, ContDiff ℝ ω fun t => (w t).gain i) ∧
  (∀ i, ContDiff ℝ ω fun t => (w t).shift i)
/-- Analytic dependence of the network weights and branches used for transfer. -/
structure Regular [Fintype I] (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M) : Prop where
  embedding : ∀ s i, ContDiff ℝ ω fun t => (W t).embedding s i
  before : ∀ n, RegularLayer fun t => (W t).before n
  Q : ∀ i k, ContDiff ℝ ω fun t => (W t).query i k
  K : ∀ i k, ContDiff ℝ ω fun t => (W t).key i k
  V : ∀ i k, ContDiff ℝ ω fun t => (W t).value i k
  qb : ∀ i, ContDiff ℝ ω fun t => (W t).qb i
  kb : ∀ i, ContDiff ℝ ω fun t => (W t).kb i
  vb : ∀ i, ContDiff ℝ ω fun t => (W t).vb i
  metric : ∀ n, RegularLayer fun t => (W t).metric n
  shift : ∀ i, ContDiff ℝ ω fun t => (W t).finalShift i
  left : ∀ i k, ContDiff ℝ ω fun t => (W t).W i k
  bW : ∀ i k, ContDiff ℝ ω fun t => (W t).bW i k
  powers : ∀ i k, ContDiff ℝ ω fun t => (W t).powers i k
  a : ∀ i k, ContDiff ℝ ω fun t => (W t).a i k
  ba : ∀ i k, ContDiff ℝ ω fun t => (W t).ba i k
  project : ∀ i k, ContDiff ℝ ω fun t => (W t).project i k
  other : RegularLayer fun t => (W t).other
  feed : RegularLayer fun t => (W t).feed
  readout : ∀ s i, ContDiff ℝ ω fun t => (W t).readout s i
  prior : ∀ j u n i, ContDiff ℝ ω fun y : Θ × (Fin M → ℝ) => (F y.1).before j u n y.2 i
  gates : ∀ n i, ContDiff ℝ ω fun y : Θ × (I → ℝ) => (F y.1).metric n y.2 i
  parallel : ∀ j i, ContDiff ℝ ω fun t => (F t).other j i
  last : ∀ i, ContDiff ℝ ω fun y : Θ × (Fin M → ℝ) => (F y.1).feed y.2 i
variable [Fintype I]
/-- Each call total preserves positivity and pointwise real analyticity. -/
def Allowed (r : Panel I O C T) : Prop := (∀ j (f : T → ℝ), (∀ u, 0 < f u) → 0 < r.total j f) ∧
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) (j : C) (f : Y → T → ℝ),
    (∀ u, ContDiffAt ℝ ω (fun z => f z u) y) → ContDiffAt ℝ ω (fun z => r.total j (f z)) y
variable [Fintype O] [Fintype H] (p : Reuse.Floors) (r : Panel I O C T)
  (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
def response (θ : Θ) (L : Mat I) (u : C × O) := logit p r W F u (θ,L)
end PLDR.Metric.Network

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
abbrev Parameters (I O H Ξ : Type) (M : ℕ) (p : Floors) := (Coord I O H M p → ℝ) × Ξ
def independent (p : Floors) (u : Parameters I O H Ξ M p) := weights p u.1
/-- Two complete SwiGLU blocks. The second output matrix and its bias
belong to the residual layer. The middle matrix maps back to width I. -/
abbrev Aff (I H : Type) := (H → I → ℝ) × (H → ℝ)
abbrev Gate (I H : Type) := Aff I H × Aff I H
abbrev Double (I H : Type) := Gate I H × Aff H I × Gate I H
def linearPart [Fintype I] (a : Aff I H) (v : I → ℝ) (k : H) := (∑ i, a.1 k i * v i) + a.2 k
def gated [Fintype I] (a : Gate I H) (v : I → ℝ) (k : H) :=
  let z := linearPart a.1 v k
  (z / (1 + Real.exp (-z))) * linearPart a.2 v k
def doubleGate [Fintype I] [Fintype H] (a : Double I H) (v : I → ℝ) := gated a.2.2 (linearPart a.2.1 (gated a.1 v))
abbrev Internal (I H Ξ : Type) (M : ℕ) (p : Floors) := (Fin p.metric.length → Double I H) × Gate (Fin M) H × Ξ
abbrev Train (I O H Ξ : Type) (M : ℕ) (p : Floors) := Parameters I O H (Internal I H Ξ M p) M p
def branches [Fintype I] [Fintype H] (p : Floors) (prior : Train I O H Ξ M p → C → T → ℕ → (Fin M → ℝ) → H → ℝ)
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
end PLDR.Metric.Network

namespace PLDR.Metric.Network
open Wires Readout Reuse Finset
variable {I C O T : Type} {d : ℕ} [NeZero d]
/-- Realize the rotated prefix, endpoint and full summation rule for one call. -/
def OrderedCall (r : Panel I O C T) (R : ℕ → Mat I) (j : C) (a : ℕ) : Prop :=
  ∃ pos : ℕ → T, (∀ k < a, r.rot j (pos k) = R k) ∧ r.rot j (r.endpoint j) = R a ∧
    ∀ f : T → ℝ, r.total j f = (∑ k ∈ range a, f (pos k)) + f (r.endpoint j)
def forSymbol (ν : ℕ) (t : Bool) (R : ℕ → Mat (ZMod d)) : Symbol d → Mat (ZMod d) :=
  Sum.elim (fun i => R (ν+i.val)) (fun j => R (endPos d ν t j.val))
end PLDR.Metric.Network

namespace PLGAVisibility
theorem mixedResponse {S B I F : Type} [Fintype S] [Fintype I] [Fintype B] [DecidableEq B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : Matrix S I ℝ) (U : Matrix S B ℝ) (X Y : Matrix B I ℝ)
    (h : Uᵀ * U = 1) (ho : Qᵀ * U = 0) (f : Mat I → F) (hd : ∀ᶠ M in 𝓝 (Qᵀ * Q), DifferentiableAt ℝ f M)
    (hc : ContinuousAt (fderiv ℝ f) (Qᵀ * Q)) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      let Z := Q + U * (s • X + t • Y)
      f (Zᵀ * Z)) 0)
      (fderiv ℝ f (Qᵀ * Q) (Xᵀ * Y + Yᵀ * X)) 0 := by sorry
theorem cyclicInjective {d : ℕ} [NeZero d] (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x) :
    Function.Injective (cyclic x).mulVec := by sorry
theorem callMinimum {d : ℕ} [NeZero d] (hd : 3 ≤ d) (k : ℕ) (M : Matrix (Outputs d k) (Coords d) ℝ)
    (hM : Function.Injective M.mulVec) : d/2+1 ≤ k := by sorry
theorem analyticTransfer {d : ℕ} [NeZero d] {Θ J : Type} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x) (A : Θ → Matrix J (Coords d) ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun y => A y i j) θ) (u : ℕ → Θ) (L : ℕ → Matrix (Outputs d (d/2+1)) J ℝ)
    (ht : Tendsto (fun n => L n * A (u n)) atTop (𝓝 (cyclic x))) :
    IsOpen {y | Function.Injective (A y).mulVec} ∧ Dense {y | Function.Injective (A y).mulVec} := by sorry
theorem anchorKernel {I : Type} [Fintype I] [DecidableEq I] (o : I)
    (L : Mat I) (hs : Lᵀ = L) (ht : ∑ i, ∑ j, L i j = 0) (ha : ∀ j, j ≠ o → (L * (1 - average I)) o j = 0)
    (hp : ∀ i j, i ≠ o → j ≠ o → (L * (1 - average I)) i j = 0 ∨ (L * (1 - average I)) j i = 0) :
    L = 0 := by sorry
theorem narrowCount (d k : ℕ) (hd : 3 ≤ d) :
    (d+1).choose 2 - 1 ≤ k*(d-1) ↔ (d+3)/2 ≤ k := by sorry
open PLDR.Visible PLDR.Metric PLDR.Narrow
theorem centeredResponse {B I F : Type} [Fintype B] [Fintype I] [Nonempty I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Mat I → F) (D : Mat I) (hd : ∀ᶠ M in 𝓝 D, DifferentiableAt ℝ f M)
    (hc : ContinuousAt (fderiv ℝ f) D) (hi : ∀ t : ℝ, f (D+t • average I) = f D) :
    HasFDerivAt (fun Z : Matrix B I ℝ => f (D + Zᵀ * Z)) (0 : Matrix B I ℝ →L[ℝ] F) 0 ∧ ∀ X Y : Matrix B I ℝ,
      (2:ℝ)⁻¹ • deriv (fun s : ℝ => deriv (fun t : ℝ =>
        let Z := s • X + t • Y
        f (D + Zᵀ * Z)) 0) 0 = fderiv ℝ f D (project (Xᵀ * Y)) := by sorry
theorem centeredDimension {I : Type} [Fintype I] [Nonempty I] :
    Module.finrank ℝ (space I) = (Fintype.card I + 1).choose 2 - 1 := by sorry
theorem reversible {B I F : Type} [Fintype B] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup F] [Module ℝ F] [Nonempty B] (J : Mat I →ₗ[ℝ] F) :
    (restricts (centered (B := B) (I := I)) (response J) ∧ restricts (response (B := B) J) centered) ↔
    Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) = (Fintype.card I + 1).choose 2 - 1 := by sorry
theorem priceEquality {B I F : Type} [Fintype B] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup F] [Module ℝ F] (J : Mat I →ₗ[ℝ] F)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) = (Fintype.card I + 1).choose 2 - 1)
    (p : (Matrix B I ℝ → Matrix B I ℝ → Mat I) → ℝ) (q : (Matrix B I ℝ → Matrix B I ℝ → F) → ℝ)
    (hp : ∀ X Y, restricts X Y → q Y ≤ p X) (hq : ∀ X Y, restricts Y X → p X ≤ q Y) :
    p centered = q (response J) := by sorry
theorem sameWireSizes {B I F : Type} [Fintype B] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup F] [Module ℝ F] [DecidableEq B] (J : Mat I →ₗ[ℝ] F)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1) (N m : ℕ) :
    wire (response (B := B) J) N m ↔ wire (centered (B := B) (I := I)) N m := by sorry
theorem throughCalls {I F : Type} [Fintype I] [Nonempty I] [AddCommGroup F] [Module ℝ F]
    (k b : ℕ) (A : space I →ₗ[ℝ] (Fin k → Fin b → ℝ))
    (D : (Fin k → Fin b → ℝ) →ₗ[ℝ] F) (h : Function.Injective (D.comp A)) :
    (Fintype.card I + 1).choose 2 - 1 ≤ k*b := by sorry
theorem wideCount (d k : ℕ) (hd : 3 ≤ d) :
    (d+1).choose 2 - 1 ≤ k*d ↔ d/2+1 ≤ k := by sorry
theorem modelAndVocab (d D v : ℕ) (hd : 3 ≤ d) (hm : d ∣ D) :
    (d+1).choose 2 - 1 ≤ (d/2+1)*min d (min (D-1) (v-1)) ↔ (if d%2 = 0 then d else 2*d) ≤ D ∧ d+d%2 ≤ v := by sorry
theorem windowBound (a d ν : ℕ) (hν : 1 ≤ ν) (Q : Matrix (Fin a) (Fin d) ℝ) (hQ : Q.rank = min a d)
    (U : Matrix (Fin a) (Fin ν) ℝ) (h : Uᵀ * U = 1) (ho : Qᵀ * U = 0) :
    d+ν ≤ a := by sorry
theorem anchorArray {q : ℕ} [NeZero q] (hq : 2 ≤ q) (x : ZMod q → ℝ) (hx : Function.Injective x) :
    Function.Injective (array x).mulVec := by sorry
theorem activationLimit {I : Type} [Fintype I] [Nonempty I] (es : List ℝ) (hne : es ≠ []) (h : ∀ e ∈ es, 0 < e)
    (t : Bool) (mask : I → I → Bool) (δ : ℝ) (a : I) (probe : I → ℝ)
    (L : Mat I) (D : ℕ → Mat I) (hD : ∀ i, Tendsto (fun n => D n i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, probe i * fderiv ℝ (entry es t (mask i a) δ a) (D n i) (L i))
      atTop (𝓝 (slope * gain es * ∑ i, if mask i a then probe i * removeMean (L i) a else 0)) := by sorry
theorem wideWitness {d : ℕ} [NeZero d] (hd : 3 ≤ d) (es : List ℝ) (hne : es ≠ [])
    (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ) (x : ZMod d → ℝ)
    (hx : Function.Injective x) (D : ℕ → Fin (d/2+1) → Mat (ZMod d))
    (hD : ∀ j i, Tendsto (fun n => D n j i) atTop (𝓝 0)) :
    Tendsto (cyclicPanel es t δ x D) atTop (𝓝 (cyclic x)) ∧
    ∀ᶠ n in atTop, Function.Injective (cyclicPanel es t δ x D n).mulVec := by sorry
theorem narrowWitness {q : ℕ} [NeZero q] (hq : 2 ≤ q) (es : List ℝ) (hne : es ≠ [])
    (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ) (x : ZMod q → ℝ)
    (hx : Function.Injective x) (D : ℕ → Option (Fin (q/2+1)) → Mat (Feature q))
    (hD : ∀ j i, Tendsto (fun n => D n j i) atTop (𝓝 0)) :
    Tendsto (anchorPanel es t δ x D) atTop (𝓝 (array x)) ∧
    ∀ᶠ n in atTop, Function.Injective (anchorPanel es t δ x D n).mulVec := by sorry
theorem keyCovariance {I : Type} [Fintype I] [DecidableEq I] (R : Mat I) (hR : Rᵀ * R = 1)
    (hn : ∀ x : I → ℝ, R *ᵥ x = -x → x = 0) (rep : I → Bool) (p : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i < 1) :
    IsUnit (keys R rep * (Matrix.diagonal p - vecMulVec p p)) := by sorry
theorem suffixCompression {T I : Type} [Fintype T] [Fintype I] [DecidableEq I]
    (E : Matrix T I ℝ) (hE : Eᵀ * E = 1) (x : T → ℝ) (e f : ℝ) (he : 0 < e) (hf : 0 < f) (z : I → ℝ)
    (hz : Eᵀ *ᵥ radial f x (radial e x (E *ᵥ z)) = 0) : z = 0 := by sorry
theorem postprocessed {W K J H Θ : Type} [Fintype W] [Fintype K] [Fintype J] [Fintype H]
    [DecidableEq W] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (A : Θ → Matrix J W ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => A x i j) θ) (Y : ℕ → Matrix K W ℝ) (M : Matrix K W ℝ)
    (hy : Tendsto Y atTop (𝓝 M)) (hm : Function.Injective M.mulVec)
    (u : ℕ → Θ) (L : ℕ → Matrix H J ℝ) (B : ℕ → Matrix H K ℝ) (P : Matrix H K ℝ)
    (hb : Tendsto B atTop (𝓝 P)) (hp : Function.Injective P.mulVec)
    (hf : ∀ᶠ n in atTop, L n * A (u n) = B n * Y n) :
    IsOpen {θ | Function.Injective (A θ).mulVec} ∧ Dense {θ | Function.Injective (A θ).mulVec} := by sorry
theorem orthogonalFrame (a d ν : ℕ) (h : d+ν ≤ a) (Q : Matrix (Fin a) (Fin d) ℝ) :
    ∃ U : Matrix (Fin a) (Fin ν) ℝ, Uᵀ * U = 1 ∧ Qᵀ * U = 0 ∧ ∀ Z : Matrix (Fin ν) (Fin d) ℝ,
        (Q+U*Z)ᵀ * (Q+U*Z) = Qᵀ * Q + Zᵀ * Z := by sorry
theorem genericWindow {a d : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (Q : Θ → Matrix (Fin a) (Fin d) ℝ) (ha : ∀ i j θ, AnalyticAt ℝ (fun x => Q x i j) θ)
    (u : Θ) (nodes c : Fin d → ℂ) (b : Fin d → Fin d → ℂ) (hin : Function.Injective nodes) (hc : ∀ j, c j ≠ 0)
    (h : ∀ i j, ∑ k, b j k * (Q u i k : ℂ) = c j * nodes j ^ i.val) :
    ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, (Q θ).rank = min a d ∧
      ∀ (ν : ℕ), 1 ≤ ν → ∀ U : Matrix (Fin a) (Fin ν) ℝ, Uᵀ * U = 1 → (Q θ)ᵀ * U = 0 → d+ν ≤ a := by sorry
section
variable {d M : ℕ} [NeZero d]
theorem decoderWitness (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1) :
    ∃ E : Matrix (Fin M) (Symbol d) ℝ, Eᵀ * E = 1 ∧ (∀ k, ∑ i, E i k = 0) ∧
    ∃ Q K V : Matrix (ZMod d) (Fin M) ℝ, ∀ L ∈ space (ZMod d),
      (∀ j i, DifferentiableAt ℝ (fun s => decoder E bs es t δ e f ρ ν R Q K V j L s i) 0) ∧
      ((∀ j i, deriv (fun s => decoder E bs es t δ e f ρ ν R Q K V j L s i) 0 = 0) → L = 0) := by sorry
theorem genericDecoder (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1) :
    let A := responseFamily M bs es t δ e f ρ ν R
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by sorry
end
theorem genericExtension {d M : ℕ} [NeZero d] {Θ O : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype O] (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1) (A : Probe d × O → Θ × Mat (ZMod d) → ℝ)
    (ha : ∀ j θ, AnalyticAt ℝ (A j) (θ,0)) (ι : (Option (ZMod d) ⊕ Probe d) ↪ O)
    (hs : ∀ E : Matrix (Fin M) (Symbol d) ℝ, Eᵀ * E = 1 → (∀ k, ∑ i, E i k = 0) →
      ∀ Q K V : Matrix (ZMod d) (Fin M) ℝ, ∃ θ : Θ, ∀ j L (s : ℝ), ∃ c : ℝ, ∀ i, A (j,ι i) (θ,s • L) =
        decoder E bs es t δ e f ρ ν R Q K V j L s i + c) :
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by sorry
theorem affineWindow {a d M : ℕ} (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (H : Matrix (Fin a) (Fin M) ℝ) :
    ∃ G : Set (Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ)), IsOpen G ∧ Dense G ∧
      ∀ p ∈ G, (Rotary.affine freq H p).rank = min a d ∧ ∀ (ν : ℕ), 1 ≤ ν → ∀ U : Matrix (Fin a) (Fin ν) ℝ,
        Uᵀ * U = 1 → (Rotary.affine freq H p)ᵀ * U = 0 → d+ν ≤ a := by sorry
theorem allFrames {a d M : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (H : Rotary.Model Θ d M → Matrix (Fin a) (Fin M) ℝ) (ha : ∀ i j p, AnalyticAt ℝ (fun y => H y i j) p) :
    ∃ G : Set (Rotary.Model Θ d M), IsOpen G ∧ Dense G ∧ ∀ p ∈ G, (Rotary.earlier freq H p).rank = min a d ∧
        ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Rotary.earlier freq H p) ν ↔ d + ν ≤ a) := by sorry
open PLDR.Metric.Reuse
theorem repeatedCyclic {d M ν : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (ZMod d)) (hr : Reuse.rotations d R) (p : Floors) (hp : p.valid) :
    let r := cyclicLayout d ν hd p.tied R
    IsOpen (Reuse.full r p M pickMask) ∧ Dense (Reuse.full r p M pickMask) := by sorry
theorem repeatedAnchor {q M ν : ℕ} [NeZero q] (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (Feature q)) (hr : Reuse.rotations q R) (p : Floors) (hp : p.valid) :
    let r := anchorLayout q ν hq p.tied R
    IsOpen (Reuse.full r p M narrowMask) ∧ Dense (Reuse.full r p M narrowMask) := by sorry
open PLDR.Metric.Network PLDR.Metric.Readout
theorem networkDistinct {d M ν : ℕ} [NeZero d] {Θ O H : Type}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype O] [Fintype H]
    (hd : 3 ≤ d) (hm : 2*d ≤ M) (hn : 2 ≤ ν) (p : Floors) (hp : p.valid)
    (ι : Alphabet d ↪ O) (R : ℕ → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1)
    (W : Θ → Weights (ZMod d) O H M) (F : Θ → Branches (ZMod d) (Probe d) (Position d) H M)
    (hw : free p W) (h : Regular W F) :
    let A : Symbol d → Mat (ZMod d) :=
      Sum.elim (fun i => R (ν+i.val)) (fun j => R (ν+d+(if p.tied then j.val else 0)))
    let Z := logit p (distinct p ι ν A R) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by sorry
theorem networkCyclic {d M ν : ℕ} [NeZero d] {Θ H : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype H]
    (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν) (p : Floors) (hp : p.valid)
    (R : ℕ → Mat (ZMod d)) (hr : Reuse.rotations d R) (W : Θ → Weights (ZMod d) (Option (ZMod d)) H M)
    (F : Θ → Branches (ZMod d) (Probe d) (Slot (ZMod d)) H M) (hw : free p W) (h : Regular W F) :
    let Z := logit p (repeatPanel (cyclicLayout d ν hd p.tied R)) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by sorry
theorem networkAnchor {q M ν : ℕ} [NeZero q] {Θ H : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype H]
    (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν) (p : Floors) (hp : p.valid)
    (R : ℕ → Mat (Feature q)) (hr : Reuse.rotations q R) (W : Θ → Weights (Feature q) (Option (ZMod q)) H M)
    (F : Θ → Branches (Feature q) (Option (Fin (q/2+1))) (Slot (ZMod q)) H M) (hw : free p W) (h : Regular W F) :
    let Z := logit p (repeatPanel (anchorLayout q ν hq p.tied R)) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by sorry
theorem networkBound {I C T O H Θ : Type} {M : ℕ} [NeZero M]
    [Fintype I] [Nonempty I] [Fintype H] [Fintype C] [Fintype O] [Nonempty O]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T) (hr : Allowed r)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (h : Regular W F) (θ : Θ) (hi : Function.Injective (jac (logit p r W F) θ)) :
    (Fintype.card I+1).choose 2-1 ≤
      Fintype.card C * min (Fintype.card I) (min (M-1) (Fintype.card O-1)) := by sorry
theorem networkResponse {I C T O H Θ B : Type} {M : ℕ}
    [Fintype I] [Nonempty I] [Fintype H] [Fintype C] [Fintype O] [Fintype B]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T) (hr : Allowed r)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (h : Regular W F) (θ : Θ) (hw : ((W θ).metric 0).out = 0) :
    let f := Network.response p r W F θ
    HasFDerivAt (fun Z : Matrix B I ℝ => f (Zᵀ * Z))
      (0 : Matrix B I ℝ →L[ℝ] (C × O → ℝ)) 0 ∧ ∀ X Y : Matrix B I ℝ,
      (2:ℝ)⁻¹ • deriv (fun s : ℝ => deriv (fun t : ℝ =>
        let Z := s • X + t • Y
        f (Zᵀ * Z)) 0) 0 = fderiv ℝ f 0 (project (Xᵀ * Y)) := by sorry
section
variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
theorem adjacentRotation (e : I ≃ Fin d) (freq : ℕ → ℝ) (n : ℕ) :
    let R := Rotary.planes e freq n
    R * Rᵀ = 1 ∧ ∀ (v : I → ℝ) (i : I), (R *ᵥ v) i = Rotary.turn freq n (v ∘ e.symm) (e i) := by sorry
theorem adjacentReuse
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (q : ℕ) (hq : q ≤ d)
    (h : ∀ k, 1 ≤ k → k ≤ d → ∀ z : Fin d → ℝ, Rotary.turn freq k z = -z → z = 0) :
    Reuse.rotations q (Rotary.planes e freq) := by sorry
end
theorem networkFrames {d M : ℕ} {I C T O H Θ : Type} [Fintype I] [DecidableEq I] [Fintype H] [Fintype C]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T) (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (hw : free p W) (h : Regular W F) (a : C → ℕ) (pos : ∀ j, Fin (a j) → T)
    (hr : ∀ j i, r.rot j (pos j i) = Rotary.planes e freq i.val) :
    let Q (θ : Θ) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
      Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i) (e.symm k)
    ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, ∀ j, (Q θ j).rank = min (a j) d ∧
      ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by sorry
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1600000 in
theorem trainableWeights {I O H C T Ξ : Type} {M : ℕ} [Fintype I] [DecidableEq I] [Fintype O] [Fintype H]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (p : Floors) (prior : Train I O H Ξ M p → C → T → ℕ → (Fin M → ℝ) → H → ℝ)
    (other : Train I O H Ξ M p → C → H → ℝ) (hb : ∀ j u n i, Built fun y : Train I O H Ξ M p × (Fin M → ℝ) =>
      prior y.1 j u n y.2 i)
    (ho : ∀ j i, Built fun t => other t j i) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    free p W ∧ Regular W (branches p prior other) ∧ ∀ x, ((W x).metric 0).out = 0 := by sorry
theorem exactResponse {B K F : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype K] [DecidableEq K] [AddCommGroup F] [Module ℝ F] (J : Mat (Option K) →ₗ[ℝ] F) (d N m : ℕ)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space (Option K)).subtype)) =
      (Fintype.card (Option K) + 1).choose 2 - 1) :
    PLDR.Visible.wire (response (B := B) J) N m ↔ ⌈(((d+2 : ℕ) : ℝ)^2 / (((d+2)*(d+3)/2-1:ℕ) : ℝ))^N⌉₊ ≤ m := by sorry
theorem repeatedOrder {q : ℕ} [NeZero q] {C I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (t : Bool) (ord : C → ℕ) (hl : ∀ j, ord j ≤ q) (R : ℕ → Mat I) (hr : rotations q R) (j : C) :
    OrderedCall (repeatPanel (schedule q n t ord R)) R j (endPos q n t (ord j)) := by sorry
theorem distinctOrder {d : ℕ} [NeZero d] {O : Type} (p : Floors) (ι : Alphabet d ↪ O) (ν : ℕ)
    (R : ℕ → Mat (ZMod d)) (j : Probe d) :
    OrderedCall (distinct p ι ν (forSymbol ν p.tied R) R) R j (endPos d ν p.tied j.val) := by sorry
theorem orderedFrames {d : ℕ} {I C T O : Type} [Fintype I] [DecidableEq I]
    {M : ℕ} {H Θ : Type} [Fintype H] [Fintype C] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T) (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (hw : free p W) (h : Regular W F) (a : C → ℕ) (order : ∀ j, OrderedCall r (Rotary.planes e freq) j (a j)) :
    ∃ pos : C → ℕ → T, (∀ j, (∀ k < a j, r.rot j (pos j k) = Rotary.planes e freq k) ∧
       (∀ f, r.total j f = (∑ k ∈ Finset.range (a j), f (pos j k)) + f (r.endpoint j))) ∧
      let Q (θ : Θ) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
        Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i.val) (e.symm k)
      ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, ∀ j, (Q θ j).rank = min (a j) d ∧
        ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by sorry
end PLGAVisibility

namespace PLDR.Metric.Network.Routing
open Matrix Wires Readout Visible Finset Reuse
open scoped Matrix.Norms.Elementwise ContDiff
set_option synthInstance.maxSize 1500
variable {I O C T H X : Type} {M : ℕ} [Fintype I] [DecidableEq I] [Fintype O] [Fintype H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev Local (I O H : Type) (M : ℕ) (p : Floors) := Train I O H (Fin 0 → ℝ) M p
structure Head (X I O H : Type) (M : ℕ) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype O] [Fintype H] where
  floors : Floors
  valid : floors.valid
  select : X →L[ℝ] Local I O H M floors
/-- Routed attention includes the row itself. The native Gram still uses the panel total,
so a new prefix requires evaluating the Gram on that prefix. -/
structure Mask (C T : Type) where
  visible : C → T → Finset T
  self : ∀ j u, u ∈ visible j u
def causal [DecidableEq T] (tokens : C → Finset T) (time : C → T → ℕ) : Mask C T where
  visible j u := insert u ((tokens j).filter fun t => time j t ≤ time j u)
  self _ _ := mem_insert_self _ _
def layerBody (p : Floors) : Local I O H M p → Branches I Unit Unit H M :=
  branches p (fun _ _ _ _ _ _ => 0) (fun _ _ _ => 0)
abbrev State (T : Type) (M : ℕ) := T → Fin M → ℝ
variable (r : Panel I O C T) (mask : Mask C T) (a : Head X I O H M) (j : C)
def qAt (x : X) (s : State T M) (u : T) :=
  let w := independent a.floors (a.select x)
  r.rot j u *ᵥ (w.query *ᵥ s u + w.qb)
def kAt (x : X) (s : State T M) (u : T) :=
  let w := independent a.floors (a.select x)
  r.rot j u *ᵥ (w.key *ᵥ s u + w.kb)
def vAt (x : X) (s : State T M) (u : T) :=
  let w := independent a.floors (a.select x)
  w.value *ᵥ s u + w.vb
def native (x : X) (s : State T M) : Mat I :=
  Matrix.of fun i k => r.total j fun u => qAt r a j x s u i * qAt r a j x s u k
def rowScore (x : X) (s : State T M) (u : T) (k : I) :=
  let g := operator a.floors (independent a.floors (a.select x))
    (layerBody a.floors (a.select x)) (native r a j x s)
  (1 / Real.sqrt (Fintype.card I)) * ∑ i, qAt r a j x s u i * g i k
def attention (x : X) (s : State T M) (u : T) (i : I) :=
  let m := fun v => Real.exp (kAt r a j x s v ⬝ᵥ rowScore r a j x s u)
  (∑ v ∈ mask.visible j u, m v * vAt a x s v i) / (∑ v ∈ mask.visible j u, m v)
/-- Each packed coordinate selects one output channel from one head.
A selector may address the same operator weights for every head. A
missing channel stands for zero padding. -/
abbrev Pack (X I O H : Type) (M : ℕ) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype O] [Fintype H] := H → Option (Head X I O H M × I)
def gather (P : Pack X I O H M) (x : X) (s : State T M) (u : T) (k : H) :=
  match P k with
  | none => 0
  | some (b,i) => attention r mask b j x s u i
inductive Block (X I O H : Type) (M : ℕ) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype O] [Fintype H]
  | heads (P : Pack X I O H M)
  | feed (A : X →L[ℝ] Gate (Fin M) H)
def run (stage : Block X I O H M) (x : X) (s : State T M) (u : T) : H → ℝ :=
  match stage with
  | .heads P => gather r mask j P x s u
  | .feed A => gated (A x) (s u)
/-- Prior blocks and parallel channels select weights from a common parameter vector.
Selectors can share weights. The witness uses the designated trainable family. -/
structure Routes (X I O H : Type) (M : ℕ) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype O] [Fintype H] where
  prior : ℕ → Block X I O H M
  parallel : Pack X I O H M
variable (A : Routes X I O H M) (W : X → Weights I O H M)
def history (x : X) : List ℝ → State T M :=
  List.rec (motive:=fun _ => State T M)
    (fun u => (W x).embedding (r.token j u)) (fun e es s u => layer ((W x).before es.length) e (s u)
      (run r mask j (A.prior es.length) x s u))
def pastFloors (p : Floors) (n : ℕ) := p.before.drop (p.before.length - n)
def previous (p : Floors) (x : X) (u : T) (n : ℕ) (_ : Fin M → ℝ) : H → ℝ :=
  run r mask j (A.prior n) x (history r mask j A W x (pastFloors p n)) u
def parallel (p : Floors) (x : X) : H → ℝ :=
  gather r mask j A.parallel x (history r mask j A W x p.before) (r.endpoint j)
variable {Ξ : Type} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (p : Floors) (R : Routes (Train I O H Ξ M p) I O H M)
def routed : Train I O H Ξ M p → Branches I C T H M := branches p
    (fun x j => previous r mask j R (independent p) p x) (fun x j => parallel r mask j R (independent p) p x)
open Narrow
/-- Parameters with injective visible Jacobian form an open dense set. -/
def Observable : Prop :=
  let Z := logit p r (independent p) (routed r mask p R)
  IsOpen {x | Function.Injective (jac Z x)} ∧ Dense {x | Function.Injective (jac Z x)}
abbrev Model (I O H Ξ : Type) (M : ℕ) (p : Floors)
    [Fintype I] [Fintype O] [Fintype H] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] :=
  Routes (Train I O H Ξ M p) I O H M
end PLDR.Metric.Network.Routing

namespace PLGAVisibility
open PLDR PLDR.Wires PLDR.Metric PLDR.Metric.Network PLDR.Metric.Network.Routing
open PLDR.Metric.Readout PLDR.Metric.Reuse PLDR.Narrow PLDR.Visible
open scoped Matrix.Norms.Elementwise ContDiff
set_option synthInstance.maxSize 1500
variable {I O C T H : Type} {M : ℕ} [Fintype I] [DecidableEq I] [Fintype O] [Fintype H]
    (r : Network.Panel I O C T) (mask : Mask C T) (j : C) {Ξ : Type} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (p : Floors) (R : Routes (Train I O H Ξ M p) I O H M)
omit [DecidableEq I] in
theorem routedStates (x : Train I O H Ξ M p) (u : T) :
    Network.state p (independent p x) (routed r mask p R x) r j u =
      history r mask j R (independent p) x p.before u := by sorry
theorem routedTraining (hp : p.valid) (hr : Allowed r) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    free p W ∧ Regular W (routed r mask p R) ∧ ∀ x, ((W x).metric 0).out = 0 := by sorry
theorem routedDimension [Nonempty I] [Nonempty O] [NeZero M] [Fintype C]
    (hp : p.valid) (hr : Allowed r) (x : Train I O H Ξ M p)
    (hi : Function.Injective (jac (logit p r (independent p) (routed r mask p R)) x)) :
    (Fintype.card I+1).choose 2-1 ≤
      Fintype.card C * min (Fintype.card I) (min (M-1) (Fintype.card O-1)) := by sorry
theorem routedFrames [Fintype C] {d : ℕ} (hp : p.valid) (hr : Allowed r)
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (a : C → ℕ) (order : ∀ j, OrderedCall r (Rotary.planes e freq) j (a j)) (obs : Observable r mask p R) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    let F := routed r mask p R
    ∃ pos : C → ℕ → T, (∀ j, (∀ k < a j, r.rot j (pos j k) = Rotary.planes e freq k) ∧
       (∀ f, r.total j f = (∑ k ∈ Finset.range (a j), f (pos j k)) + f (r.endpoint j))) ∧
      let Q (θ : Train I O H Ξ M p) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
        Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i.val) (e.symm k)
      ∃ G : Set (Train I O H Ξ M p), IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, Function.Injective (jac (logit p r W F) θ) ∧
        ∀ j, (Q θ j).rank = min (a j) d ∧ ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by sorry
variable {d q ν : ℕ} [NeZero d] [NeZero q]
theorem routedDistinct (hd : 3 ≤ d) (hm : 2*d ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (ι : Alphabet d ↪ O) (U : ℕ → Mat (ZMod d)) (hu : ∀ k, U k * (U k)ᵀ = 1)
    (m : Mask (Probe d) (Position d)) (P : Model (ZMod d) O H Ξ M p) :
    Observable (distinct p ι ν (forSymbol ν p.tied U) U) m p P := by sorry
theorem routedCyclic (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (U : ℕ → Mat (ZMod d)) (hu : rotations d U)
    (m : Mask (Probe d) (Slot (ZMod d))) (P : Model (ZMod d) (Option (ZMod d)) H Ξ M p) :
    Observable (repeatPanel (cyclicLayout d ν hd p.tied U)) m p P := by sorry
theorem routedAnchor (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (U : ℕ → Mat (Feature q)) (hu : rotations q U) (m : Mask (Option (Fin (q/2+1))) (Slot (ZMod q)))
    (P : Model (Feature q) (Option (ZMod q)) H Ξ M p) :
    Observable (repeatPanel (anchorLayout q ν hq p.tied U)) m p P := by sorry
end PLGAVisibility

namespace PLGAVisibility
open PLDR.Metric
variable {I : Type} [Fintype I] [Nonempty I]

/-- Centered logits, centered log probabilities and all pairwise log odds determine each other. -/
theorem logOdds (x : I → ℝ) :
    let p := fun i => Real.exp (x i) / ∑ k, Real.exp (x k)
    removeMean (fun i => Real.log (p i)) = removeMean x ∧
    (∀ i j, Real.log (p i / p j) = removeMean x i - removeMean x j) ∧
    ∀ i, removeMean x i = (∑ j, Real.log (p i / p j)) / Fintype.card I := by
  sorry
end PLGAVisibility
