module
public import Proofs.Distinct
public import Proofs.Repeated

/-! Analyticity from scalar weight coordinates and residual branches.
The branch inputs may depend on all the parameters and the current
hidden vector. Only the active score vector carries the intervention. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset
open scoped Matrix.Norms.Elementwise ContDiff

variable {X Θ I J H C T O : Type} {M : ℕ}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

def RegularLayer (w : Θ → Residual I H) : Prop :=
  (∀ i k, ContDiff ℝ ω fun t => (w t).out i k) ∧
  (∀ i, ContDiff ℝ ω fun t => (w t).bias i) ∧
  (∀ i, ContDiff ℝ ω fun t => (w t).gain i) ∧
  (∀ i, ContDiff ℝ ω fun t => (w t).shift i)

structure Regular [Fintype I] (W : Θ → Weights I O H M)
    (F : Θ → Branches I C T H M) : Prop where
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

variable [Fintype I] [Fintype H] {x : X} {t : X → Θ}

theorem smooth_layer (ht : ContDiffAt ℝ ω t x) (w : Θ → Residual I H)
    (hw : RegularLayer w) (e : ℝ) (he : 0 < e)
    {v : X → I → ℝ} {u : X → H → ℝ}
    (hv : ∀ i, ContDiffAt ℝ ω (fun y => v y i) x)
    (hu : ∀ i, ContDiffAt ℝ ω (fun y => u y i) x) (i : I) :
    ContDiffAt ℝ ω (fun y => layer (w (t y)) e (v y) (u y) i) x := by
  obtain ⟨a,b,c,d⟩ := hw
  have h (k : I) : ContDiffAt ℝ ω
      (fun y => (v y + (w (t y)).out *ᵥ u y + (w (t y)).bias) k) x :=
    ((hv k).add (ContDiffAt.sum (s:=univ) fun j _ =>
      ((a k j).contDiffAt.comp x ht).mul (hu j))).add ((b k).contDiffAt.comp x ht)
  exact (((c i).contDiffAt.comp x ht).mul (smooth_normal h e he i)).add ((d i).contDiffAt.comp x ht)

theorem smooth_layers (ht : ContDiffAt ℝ ω t x) (w : Θ → ℕ → Residual I H)
    (hw : ∀ n, RegularLayer (fun z => w z n))
    (f : Θ → ℕ → (I → ℝ) → H → ℝ)
    (hf : ∀ n i, ContDiff ℝ ω (fun z : Θ × (I → ℝ) => f z.1 n z.2 i))
    (es : List ℝ) (he : ∀ e ∈ es, 0 < e)
    {v : X → I → ℝ} (hv : ∀ i, ContDiffAt ℝ ω (fun y => v y i) x) (i : I) :
    ContDiffAt ℝ ω (fun y => layers (w (t y)) (f (t y)) (v y) es i) x := by
  induction es generalizing i with
  | nil => exact hv i
  | cons e es ih =>
    have h := ih (fun k hk => he k (by simp [hk]))
    exact smooth_layer ht _ (hw es.length) e (he _ (by simp)) h
      (u:=fun y => f (t y) es.length (layers (w (t y)) (f (t y)) (v y) es))
      (fun k => (hf _ k).contDiffAt.comp x (ht.prodMk (contDiffAt_pi.mpr h))) i

theorem smooth_mv [Fintype J] {P : X → Matrix J I ℝ} {v : X → I → ℝ}
    (hP : ∀ i k, ContDiffAt ℝ ω (fun y => P y i k) x)
    (hv : ∀ i, ContDiffAt ℝ ω (fun y => v y i) x) (i : J) :
    ContDiffAt ℝ ω (fun y => (P y *ᵥ v y) i) x :=
  ContDiffAt.sum (s:=univ) fun k _ => (hP i k).mul (hv k)

variable {W : Θ → Weights I O H M} {F : Θ → Branches I C T H M}
  (p : Reuse.Floors) (r : Panel I O C T)

theorem smooth_operator (hp : p.valid) (h : Regular W F) (ht : ContDiffAt ℝ ω t x)
    {D : X → Mat I} (hd : ∀ i k, ContDiffAt ℝ ω (fun y => D y i k) x) (i k : I) :
    ContDiffAt ℝ ω (fun y => operator p (W (t y)) (F (t y)) (D y) i k) x := by
  have l (j a : I) : ContDiffAt ℝ ω
      (fun y => learned p (W (t y)) (F (t y)) (D y) j a) x :=
    (smooth_layers ht (fun z => (W z).metric) h.metric (fun z => (F z).metric) h.gates
      p.metric hp.2.2.1 (v:=fun y => D y j) (hd j) a).add ((h.shift a).contDiffAt.comp x ht)
  let Z := fun y => (W (t y)).W * learned p (W (t y)) (F (t y)) (D y) +
    if p.tied then 0 else (W (t y)).bW
  have z (j : I) : ContDiffAt ℝ ω (fun y => Z y j k) x := by
    refine (ContDiffAt.sum (s:=univ) fun a _ =>
      ((h.left j a).contDiffAt.comp x ht).mul (l a k)).add ?_
    cases h' : p.tied
    · exact (h.bW j k).contDiffAt.comp x ht
    · exact contDiffAt_const
  have g (j : I) : ContDiffAt ℝ ω (fun y =>
      Real.exp ((W (t y)).powers j k * Real.log (activation (Z y j k) + p.δ))) x := by
    have s := ((z j).pow 2).div (contDiffAt_const (c:=(1:ℝ)) |>.add (z j).neg.exp)
      (by dsimp; positivity)
    exact (((h.powers j k).contDiffAt.comp x ht).mul ((s.add contDiffAt_const).log
      (positive_base p hp.2.2.2.2.2 _).ne')).exp
  refine (ContDiffAt.sum (s:=univ) fun a _ =>
    ((h.a i a).contDiffAt.comp x ht).mul (g a)).add ?_
  cases h' : p.tied
  · exact (h.ba i k).contDiffAt.comp x ht
  · exact contDiffAt_const

def Allowed (r : Panel I O C T) : Prop :=
  (∀ j (f : T → ℝ), (∀ u, 0 < f u) → 0 < r.total j f) ∧
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) (j : C) (f : Y → T → ℝ),
    (∀ u, ContDiffAt ℝ ω (fun z => f z u) y) →
      ContDiffAt ℝ ω (fun z => r.total j (f z)) y

theorem distinct_allowed {d : ℕ} [NeZero d] (ι : Alphabet d ↪ O) (ν : ℕ) (hn : 0 < ν)
    (R : Symbol d → Mat (ZMod d)) (S : ℕ → Mat (ZMod d)) :
    Allowed (distinct p ι ν R S) := by
  constructor
  · intro j f hf
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (sum_pos (fun i _ => hf (.inl i)) (nonempty_range_iff.mpr hn.ne'))
      (sum_nonneg fun i _ => (hf (.inr (.inl i))).le))
      (sum_nonneg fun i _ => (hf (.inr (.inr i))).le)
  intro Y _ _ y j f hf
  exact ((ContDiffAt.sum (s:=range ν) fun i _ => hf (.inl i)).add
    (ContDiffAt.sum (s:=univ) fun i _ => hf (.inr (.inl i)))).add
    (ContDiffAt.sum (s:=included p.tied j) fun i _ => hf (.inr (.inr i)))

theorem repeat_allowed {A : Type} [Fintype A] [DecidableEq I]
    (s : Reuse.Layout I A C) (hr : s.valid) : Allowed (repeatPanel s) := by
  constructor
  · intro j f hf
    refine add_pos_of_pos_of_nonneg
      (sum_pos (fun i _ => hf (.inl i)) (nonempty_range_iff.mpr (hr.2.2.2.1 j).ne'))
      (sum_nonneg fun i _ => add_nonneg (hf (.inr (i,false))).le ?_)
    split
    · exact (hf _).le
    · exact le_rfl
  intro Y _ _ y j f hf
  refine (ContDiffAt.sum (s:=range (s.padding j)) fun i _ => hf (.inl i)).add
    (ContDiffAt.sum (s:=univ) fun i _ => (hf (.inr (i,false))).add ?_)
  cases h : s.repeated j i
  · exact contDiffAt_const
  · exact hf _

theorem smooth_state (hp : p.valid) (h : Regular W F) (ht : ContDiffAt ℝ ω t x)
    (j : C) (u : T) (k : Fin M) :
    ContDiffAt ℝ ω (fun y => state p (W (t y)) (F (t y)) r j u k) x :=
  smooth_layers ht (fun z => (W z).before) h.before (fun z => (F z).before j u) (h.prior j u)
    p.before hp.1 (v:=fun y => (W (t y)).embedding (r.token j u))
    (fun i => (h.embedding _ i).contDiffAt.comp x ht) k

theorem smooth_query (hp : p.valid) (h : Regular W F) (ht : ContDiffAt ℝ ω t x)
    (j : C) (u : T) (k : I) :
    ContDiffAt ℝ ω (fun y => query p (W (t y)) (F (t y)) r j u k) x :=
  ContDiffAt.sum (s:=univ) fun i _ => contDiffAt_const.mul
    ((ContDiffAt.sum (s:=univ) fun a _ => ((h.Q i a).contDiffAt.comp x ht).mul
      (smooth_state p r hp h ht j u a)).add ((h.qb i).contDiffAt.comp x ht))

theorem smooth_key (hp : p.valid) (h : Regular W F) (ht : ContDiffAt ℝ ω t x)
    (j : C) (u : T) (k : I) :
    ContDiffAt ℝ ω (fun y => key p (W (t y)) (F (t y)) r j u k) x :=
  ContDiffAt.sum (s:=univ) fun i _ => contDiffAt_const.mul
    ((ContDiffAt.sum (s:=univ) fun a _ => ((h.K i a).contDiffAt.comp x ht).mul
      (smooth_state p r hp h ht j u a)).add ((h.kb i).contDiffAt.comp x ht))

theorem smooth_value (hp : p.valid) (h : Regular W F) (ht : ContDiffAt ℝ ω t x)
    (j : C) (u : T) (k : I) :
    ContDiffAt ℝ ω (fun y => value p (W (t y)) (F (t y)) r j u k) x :=
  (ContDiffAt.sum (s:=univ) fun a _ => ((h.V k a).contDiffAt.comp x ht).mul
    (smooth_state p r hp h ht j u a)).add ((h.vb k).contDiffAt.comp x ht)

theorem smooth_score (hp : p.valid) (hr : Allowed r) (h : Regular W F)
    (ht : ContDiffAt ℝ ω t x) {L : X → Mat I}
    (hL : ∀ i k, ContDiffAt ℝ ω (fun y => L y i k) x) (j : C) (k : I) :
    ContDiffAt ℝ ω (fun y => score p (W (t y)) (F (t y)) r j (L y) k) x := by
  let D := fun y => gram p (W (t y)) (F (t y)) r j + L y
  have a (i l : I) : ContDiffAt ℝ ω (fun y => D y i l) x :=
    (hr.2 x j (fun y u => query p (W (t y)) (F (t y)) r j u i *
      query p (W (t y)) (F (t y)) r j u l)
      (fun u => (smooth_query p r hp h ht j u i).mul (smooth_query p r hp h ht j u l))).add (hL i l)
  exact contDiffAt_const.mul (ContDiffAt.sum (s:=univ) fun i _ =>
    (smooth_query p r hp h ht j (r.endpoint j) i).mul (smooth_operator p hp h ht (D:=D) a i k))

theorem smooth_head (hp : p.valid) (hr : Allowed r) (h : Regular W F)
    (ht : ContDiffAt ℝ ω t x) {z : X → I → ℝ}
    (hz : ∀ i, ContDiffAt ℝ ω (fun y => z y i) x) (j : C) (i : I) :
    ContDiffAt ℝ ω (fun y => head p (W (t y)) (F (t y)) r j (z y) i) x := by
  let m := fun y => mass p (W (t y)) (F (t y)) r j (z y)
  have a (u : T) : ContDiffAt ℝ ω (fun y => m y u) x :=
    (ContDiffAt.sum (s:=univ) fun k _ => (smooth_key p r hp h ht j u k).mul (hz k)).exp
  exact (hr.2 x j (fun y u => m y u * value p (W (t y)) (F (t y)) r j u i)
    (fun u => (a u).mul (smooth_value p r hp h ht j u i))).div (hr.2 x j m a)
      (hr.1 j (m x) (fun _ => Real.exp_pos _)).ne'

def residual (w : Weights I O H M) (b : Branches I C T H M)
    (j : C) (z : I → ℝ) :=
  state p w b r j (r.endpoint j) + w.project *ᵥ head p w b r j z

theorem smooth_residual (hp : p.valid) (hr : Allowed r) (h : Regular W F)
    (ht : ContDiffAt ℝ ω t x) {z : X → I → ℝ}
    (hz : ∀ i, ContDiffAt ℝ ω (fun y => z y i) x) (j : C) (i : Fin M) :
    ContDiffAt ℝ ω (fun y => residual p r (W (t y)) (F (t y)) j (z y) i) x :=
  (smooth_state p r hp h ht j (r.endpoint j) i).add
    (ContDiffAt.sum (s:=univ) fun k _ =>
      ((h.project i k).contDiffAt.comp x ht).mul (smooth_head p r hp hr h ht hz j k))

def projectLogits (w : Weights I O H M) (b : Branches I C T H M)
    (j : C) (v : Fin M → ℝ) (s : O) :=
  (if p.tied then w.embedding else w.readout) s ⬝ᵥ suffix p w b j v

theorem smooth_output (hp : p.valid) (h : Regular W F) (ht : ContDiffAt ℝ ω t x)
    {v : X → Fin M → ℝ} (hv : ∀ i, ContDiffAt ℝ ω (fun y => v y i) x) (j : C) (s : O) :
    ContDiffAt ℝ ω (fun y => projectLogits p (W (t y)) (F (t y)) j (v y) s) x := by
  let u := fun y => layer (W (t y)).other p.e (v y) ((F (t y)).other j)
  have a (i : Fin M) : ContDiffAt ℝ ω (fun y => u y i) x :=
    smooth_layer ht _ h.other _ hp.2.2.2.1 hv
      (u:=fun y => (F (t y)).other j) (fun k => (h.parallel j k).contDiffAt.comp x ht) i
  have c (i : Fin M) : ContDiffAt ℝ ω (fun y => suffix p (W (t y)) (F (t y)) j (v y) i) x :=
    smooth_layer ht _ h.feed _ hp.2.2.2.2.1 a (u:=fun y => (F (t y)).feed (u y))
      (fun k => (h.last k).contDiffAt.comp x (ht.prodMk (contDiffAt_pi.mpr a))) i
  refine ContDiffAt.sum (s:=univ) fun k _ => ContDiffAt.mul ?_ (c k)
  cases h' : p.tied
  · exact (h.readout s k).contDiffAt.comp x ht
  · exact (h.embedding s k).contDiffAt.comp x ht

variable [Fintype O]

theorem analytic (hp : p.valid) (hr : Allowed r) (h : Regular W F) (u : C × O) (θ : Θ) :
    AnalyticAt ℝ (logit p r W F u) (θ,0) := by
  let v (y : Θ × Mat I) := hidden p (W y.1) (F y.1) r u.1 y.2
  have hv (i : Fin M) : ContDiffAt ℝ ω (fun y => v y i) (θ,0) :=
    smooth_residual p r hp hr h contDiffAt_fst
      (z:=fun y : Θ × Mat I => score p (W y.1) (F y.1) r u.1 y.2)
      (smooth_score p r hp hr h contDiffAt_fst (L:=Prod.snd) (by intros; fun_prop) u.1) u.1 i
  exact (smooth_mean (u:=fun y : Θ × Mat I => raw p (W y.1) (F y.1) r u.1 y.2)
    (smooth_output p hp h contDiffAt_fst hv u.1) u.2).analyticAt

end PLDR.Metric.Network
