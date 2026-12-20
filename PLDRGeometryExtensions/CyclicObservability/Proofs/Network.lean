module
public import Proofs.Lift
public import Proofs.ReuseSchedule

/-! A final-head intervention in a residual network. The inputs to the
last linear maps of inactive branches can be arbitrary. Only their free
output weights are set to zero in the witness. Both left factors, biases,
powers, affine projections and the tied or independent readout enter the
forward computation. Lists of floors run from outermost to innermost. -/

@[expose] public section
noncomputable section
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

structure Panel (I O C T : Type) where
  token : C → T → O
  rot : C → T → Mat I
  endpoint : C → T
  total : C → (T → ℝ) → ℝ

variable {I O H T C : Type} {M : ℕ}

def neutral : Residual I H := ⟨0,0,fun _ => 1,0⟩

def layer [Fintype I] [Fintype H] (w : Residual I H) (e : ℝ)
    (x : I → ℝ) (z : H → ℝ) (i : I) :=
  w.gain i * unitGain e (x + w.out *ᵥ z + w.bias) i + w.shift i

def layers [Fintype I] [Fintype H] (w : ℕ → Residual I H)
    (f : ℕ → (I → ℝ) → H → ℝ) (x : I → ℝ) : List ℝ → I → ℝ
  | [] => x
  | e :: es =>
    let u := layers w f x es
    layer (w es.length) e u (f es.length u)

@[simp] theorem layer_zero [Fintype H] [Fintype I] (e : ℝ) (x : I → ℝ) (z : H → ℝ) :
    layer neutral e x z = unitGain e x := by
  funext i
  simp [layer,neutral]

@[simp] theorem layers_zero [Fintype H] [Fintype I]
    (f : ℕ → (I → ℝ) → H → ℝ) (x : I → ℝ) (es : List ℝ) :
    layers (fun _ => neutral) f x es = stack es x := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [layers,layer_zero,ih,stack]

def scaled (M : ℕ) (es : List ℝ) (n : ℕ) : Residual (Fin M) H :=
  { neutral with gain := fun _ => Real.sqrt (1 / (M:ℝ) + es.reverse[n]?.getD 0) }

def unitOrZero (x : Fin M → ℝ) : Prop :=
  x = 0 ∨ ((∑ i, x i) = 0 ∧ (∑ i, (x i)^2) = 1)

theorem column_unit {A : Type} [DecidableEq A] (E : Matrix (Fin M) A ℝ)
    (ho : Eᵀ * E = 1) (hc : ∀ k, ∑ i, E i k = 0) (i : A) : unitOrZero (Eᵀ i) := by
  right
  refine ⟨hc i,?_⟩
  have a := congrArg (fun m => m i i) ho
  simpa [sq,Matrix.mul_apply] using a

theorem pre_identity [Fintype H] (bs : List ℝ) (hb : ∀ e ∈ bs, 0 < e)
    (f : ℕ → (Fin M → ℝ) → H → ℝ) (x : Fin M → ℝ) (hx : unitOrZero x)
    (es : List ℝ) (ht : ∃ ts, bs = ts ++ es) :
    layers (scaled M bs) f x es = x := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ts,rfl⟩ := ht
    have hv : 0 < e := hb e (by simp)
    rw [layers,ih ⟨ts ++ [e],by simp⟩]
    funext i
    have eq : ((ts ++ e :: es).reverse[es.length]?).getD 0 = e := by
      simp [List.append_assoc]
    rcases hx with rfl | ⟨hc,ho⟩
    · simp [layer,scaled,neutral,unitGain,removeMean]
    have a : removeMean x = x := by funext j; simp [removeMean,hc]
    simp only [layer,scaled,neutral,zero_mulVec,Pi.zero_apply,add_zero,eq,unitGain,a,ho,Fintype.card_fin]
    have hn : 0 < Real.sqrt (1 / (M:ℝ) + e) := by positivity
    field_simp

def indicator (b : Bool) : ℝ := if b then 1 else 0

def setting [DecidableEq I] (p : Floors) (B : I → I → Bool)
    (E : O → Fin M → ℝ) (Q K V : Matrix I (Fin M) ℝ) (q : I → ℝ)
    (U : Matrix (Fin M) I ℝ) : Weights I O H M where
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

variable [Fintype I] [Fintype H] (p : Floors)
  (w : Weights I O H M) (b : Branches I C T H M)

def learned (D : Mat I) : Mat I :=
  Matrix.of fun i => layers w.metric b.metric (D i) p.metric + w.finalShift

def operator (D : Mat I) : Mat I :=
  let Z := w.W * learned p w b D + if p.tied then 0 else w.bW
  let P := Matrix.of fun i j => Real.exp (w.powers i j * Real.log (activation (Z i j) + p.δ))
  w.a * P + if p.tied then 0 else w.ba

theorem positive_base (h : 0 < p.δ) (x : ℝ) : 0 < activation x + p.δ := by
  unfold activation
  positivity

theorem operator_set [DecidableEq I] (hp : p.valid) (B : I → I → Bool)
    (E : O → Fin M → ℝ) (Q K V : Matrix I (Fin M) ℝ) (q : I → ℝ)
    (U : Matrix (Fin M) I ℝ) (D : Mat I) (i j : I) :
    operator p (setting p B E Q K V q U) b D i j =
      entry p.metric p.tied (B i j) p.δ j (D i) := by
  have h := positive_base p hp.2.2.2.2.2
  cases ht : p.tied <;> cases hb : B i j <;>
    simp [operator,learned,setting,entry,interaction,ht,hb,indicator,Real.exp_log (h _),sub_eq_add_neg]


variable (r : Panel I O C T)

def state (j : C) (u : T) :=
  layers w.before (b.before j u) (w.embedding (r.token j u)) p.before

def query (j : C) (u : T) :=
  r.rot j u *ᵥ (w.query *ᵥ state p w b r j u + w.qb)

def key (j : C) (u : T) :=
  r.rot j u *ᵥ (w.key *ᵥ state p w b r j u + w.kb)

def value (j : C) (u : T) :=
  w.value *ᵥ state p w b r j u + w.vb

def gram (j : C) : Mat I :=
  Matrix.of fun i k => r.total j (fun u => query p w b r j u i * query p w b r j u k)

def score (j : C) (L : Mat I) (k : I) :=
  (1 / Real.sqrt (Fintype.card I)) * ∑ i, query p w b r j (r.endpoint j) i *
    operator p w b (gram p w b r j + L) i k

def mass (j : C) (z : I → ℝ) (u : T) :=
  Real.exp (key p w b r j u ⬝ᵥ z)

def head (j : C) (z : I → ℝ) (i : I) :=
  r.total j (fun u => mass p w b r j z u * value p w b r j u i) /
    r.total j (mass p w b r j z)

def hidden (j : C) (L : Mat I) :=
  state p w b r j (r.endpoint j) + w.project *ᵥ head p w b r j (score p w b r j L)

def suffix (j : C) (x : Fin M → ℝ) :=
  let y := layer w.other p.e x (b.other j)
  layer w.feed p.f y (b.feed y)

def raw (j : C) (L : Mat I) (i : O) :=
  (if p.tied then w.embedding else w.readout) i ⬝ᵥ suffix p w b j (hidden p w b r j L)

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype O]

def logit (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (u : C × O) (y : Θ × Mat I) :=
  removeMean (raw p (W y.1) (F y.1) r u.1 y.2) u.2

/-- It suffices to be able to assign the free weights with the other
output matrices disabled. There is no restriction on the branch values. -/
def free [DecidableEq I] (W : Θ → Weights I O H M) : Prop :=
  ∀ B E Q K V q U, ∃ θ, W θ = setting p B E Q K V q U

variable [DecidableEq I]

omit [Fintype I] [Fintype O] in
theorem state_set (hp : p.valid) (B : I → I → Bool)
    (E : O → Fin M → ℝ) (Q K V : Matrix I (Fin M) ℝ) (q : I → ℝ)
    (U : Matrix (Fin M) I ℝ) (j : C) (u : T)
    (h : unitOrZero (E (r.token j u))) :
    state p (setting p B E Q K V q U) b r j u =
      E (r.token j u) := by
  exact pre_identity p.before hp.1 _ _ h _ ⟨[],rfl⟩

omit [Fintype I] [Fintype O] in
theorem suffix_set (B : I → I → Bool)
    (E : O → Fin M → ℝ) (Q K V : Matrix I (Fin M) ℝ) (q : I → ℝ)
    (U : Matrix (Fin M) I ℝ) (j : C) (x : Fin M → ℝ) :
    suffix p (setting p B E Q K V q U) b j x = unitGain p.f (unitGain p.e x) := by
  simp only [suffix,setting,layer_zero]

omit [Fintype O] in
theorem score_set (hp : p.valid) (B : I → I → Bool)
    (E : O → Fin M → ℝ) (Q K V : Matrix I (Fin M) ℝ) (q : I → ℝ)
    (U : Matrix (Fin M) I ℝ) (j : C) (L : Mat I) :
    let w := setting (H:=H) p B E Q K V q U
    score p w b r j L = fun k =>
      (1 / Real.sqrt (Fintype.card I)) * ∑ i, query p w b r j (r.endpoint j) i *
        entry p.metric p.tied (B i k) p.δ k (gram p w b r j i + L i) := by
  funext k
  simp only [score,operator_set p b hp]
  rfl

omit [Fintype O] in
theorem raw_set (B : I → I → Bool)
    (E : O → Fin M → ℝ) (Q K V : Matrix I (Fin M) ℝ) (q : I → ℝ)
    (U : Matrix (Fin M) I ℝ) (j : C) (L : Mat I) (i : O) :
    let w := setting (H:=H) p B E Q K V q U
    raw p w b r j L i = E i ⬝ᵥ unitGain p.f (unitGain p.e (hidden p w b r j L)) := by
  simp only [raw,suffix_set]
  split <;> rfl

end PLDR.Metric.Network
