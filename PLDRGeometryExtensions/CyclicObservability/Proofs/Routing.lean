module
public import Proofs.Coordinates
public import Proofs.Order
public import Proofs.Necessary

/-! Hidden-state routing. Each head gathers the entire Gram over the
current call, then masks its softmax to the allowed positions. Selectors
are linear coordinate maps from the full space of trainable parameters.
They allow shared metric blocks and independent query, key and value
weights. No regularity hypothesis on the resulting branch functions
is made. -/
@[expose] public section
noncomputable section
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

structure Mask (C T : Type) where
  visible : C → T → Finset T
  self : ∀ j u, u ∈ visible j u

def causal [DecidableEq T] (tokens : C → Finset T) (time : C → T → ℕ) : Mask C T where
  visible j u := insert u ((tokens j).filter fun t => time j t ≤ time j u)
  self _ _ := mem_insert_self _ _

def layerBody (p : Floors) : Local I O H M p → Branches I Unit Unit H M :=
  branches p (fun _ _ _ _ _ _ => 0) (fun _ _ _ => 0)

theorem smooth_body (p : Floors) :
    Regular (independent p) (layerBody (I:=I) (O:=O) (H:=H) (M:=M) p) := by
  exact (trainable (I:=I) (O:=O) (H:=H) (C:=Unit) (T:=Unit) (Ξ:=Fin 0 → ℝ) (M:=M)
    p (fun _ _ _ _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => .constant 0)
    (fun _ _ => .constant 0)).2.1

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

def Smooth (s : X → State T M) : Prop :=
  ∀ u i, ContDiff ℝ ω fun x => s x u i

set_option maxHeartbeats 1400000 in
theorem smooth_attention (hr : Allowed r) {s : X → State T M} (hs : Smooth s) (u : T) (i : I) :
    ContDiff ℝ ω fun x => attention r mask a j x (s x) u i := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h := smooth_body (I:=I) (O:=O) (H:=H) (M:=M) a.floors
  have ht : ContDiffAt ℝ ω a.select x := a.select.contDiff.contDiffAt
  have hq (v : T) (k : I) : ContDiffAt ℝ ω (fun y => qAt r a j y (s y) v k) x :=
    smooth_mv (P:=fun _ => r.rot j v) (v:=fun y =>
      (independent a.floors (a.select y)).query *ᵥ s y v + (independent a.floors (a.select y)).qb)
      (fun _ _ => contDiffAt_const) (fun m => (smooth_mv (P:=fun y =>
        (independent a.floors (a.select y)).query) (v:=fun y => s y v)
        (fun l b => (h.Q l b).contDiffAt.comp x ht) (fun l => (hs v l).contDiffAt) m).add
        ((h.qb m).contDiffAt.comp x ht)) k
  have hk (v : T) (k : I) : ContDiffAt ℝ ω (fun y => kAt r a j y (s y) v k) x :=
    smooth_mv (P:=fun _ => r.rot j v) (v:=fun y =>
      (independent a.floors (a.select y)).key *ᵥ s y v + (independent a.floors (a.select y)).kb)
      (fun _ _ => contDiffAt_const) (fun m => (smooth_mv (P:=fun y =>
        (independent a.floors (a.select y)).key) (v:=fun y => s y v)
        (fun l b => (h.K l b).contDiffAt.comp x ht) (fun l => (hs v l).contDiffAt) m).add
        ((h.kb m).contDiffAt.comp x ht)) k
  have hv (v : T) : ContDiffAt ℝ ω (fun y => vAt a y (s y) v i) x :=
    (smooth_mv (P:=fun y => (independent a.floors (a.select y)).value) (v:=fun y => s y v)
        (fun l b => (h.V l b).contDiffAt.comp x ht) (fun l => (hs v l).contDiffAt) i).add
        ((h.vb i).contDiffAt.comp x ht)
  have hg (l b : I) : ContDiffAt ℝ ω (fun y => native r a j y (s y) l b) x :=
    hr.2 x j (fun y v => qAt r a j y (s y) v l * qAt r a j y (s y) v b)
      (fun v => (hq v l).mul (hq v b))
  have hz (b : I) : ContDiffAt ℝ ω (fun y => rowScore r a j y (s y) u b) x :=
    contDiffAt_const.mul (ContDiffAt.sum (s:=univ) fun l _ =>
      (hq u l).mul (smooth_operator a.floors a.valid h ht
        (D:=fun y => native r a j y (s y)) hg l b))
  let m := fun y v => Real.exp (kAt r a j y (s y) v ⬝ᵥ rowScore r a j y (s y) u)
  have hm (v : T) : ContDiffAt ℝ ω (fun y => m y v) x :=
    (ContDiffAt.sum (s:=univ) fun l _ => (hk v l).mul (hz l)).exp
  have hp : 0 < ∑ v ∈ mask.visible j u, m x v :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨u,mask.self j u⟩
  exact (ContDiffAt.sum (s:=mask.visible j u) fun v _ => (hm v).mul (hv v)).div
    (ContDiffAt.sum (s:=mask.visible j u) fun v _ => hm v) hp.ne'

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

theorem smooth_gather (P : Pack X I O H M) (hr : Allowed r)
    {s : X → State T M} (hs : Smooth s) (u : T) (k : H) :
    ContDiff ℝ ω fun x => gather r mask j P x (s x) u k := by
  unfold gather
  cases P k with
  | none => exact contDiff_const
  | some b => exact smooth_attention r mask _ j hr hs u _

theorem smooth_run (stage : Block X I O H M) (hr : Allowed r)
    {s : X → State T M} (hs : Smooth s) (u : T) (k : H) :
    ContDiff ℝ ω fun x => run r mask j stage x (s x) u k := by
  cases stage with
  | heads P => exact smooth_gather r mask j P hr hs u k
  | feed A => exact gate_reg (a:=A) (v:=fun x => s x u) A.contDiff (hs u) k

structure Routes (X I O H : Type) (M : ℕ) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype I] [Fintype O] [Fintype H] where
  prior : ℕ → Block X I O H M
  parallel : Pack X I O H M

variable (A : Routes X I O H M) (W : X → Weights I O H M)

def history (x : X) : List ℝ → State T M :=
  List.rec (motive:=fun _ => State T M)
    (fun u => (W x).embedding (r.token j u))
    (fun e es s u => layer ((W x).before es.length) e (s u)
      (run r mask j (A.prior es.length) x s u))

set_option maxHeartbeats 700000 in
theorem smooth_history {F : X → Branches I C T H M}
    (h : Regular W F) (hr : Allowed r)
    (es : List ℝ) (he : ∀ e ∈ es, 0 < e) :
    Smooth (fun x => history r mask j A W x es) := by
  induction es with
  | nil => exact fun u i => h.embedding (r.token j u) i
  | cons e es ih =>
    have hs := ih (fun t ht => he _ (List.mem_cons_of_mem e ht))
    intro u i
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rw [show (fun y => history r mask j A W y (e :: es) u i) =
      (fun y => layer ((W y).before es.length) e (history r mask j A W y es u)
        (run r mask j (A.prior es.length) y (history r mask j A W y es) u) i) by
      funext y; rw [history]]
    exact smooth_layer (t:=id) contDiffAt_id _ (h.before es.length) e (he e (by simp))
      (v:=fun y => history r mask j A W y es u)
      (u:=fun y => run r mask j (A.prior es.length) y (history r mask j A W y es) u)
      (fun i => (hs u i).contDiffAt)
      (fun k => (smooth_run r mask j _ hr hs u k).contDiffAt) i

def pastFloors (p : Floors) (n : ℕ) := p.before.drop (p.before.length - n)

def previous (p : Floors) (x : X) (u : T) (n : ℕ) (_ : Fin M → ℝ) : H → ℝ :=
  run r mask j (A.prior n) x (history r mask j A W x (pastFloors p n)) u

def parallel (p : Floors) (x : X) : H → ℝ :=
  gather r mask j A.parallel x (history r mask j A W x p.before) (r.endpoint j)

omit [DecidableEq I] in
theorem state_matches (p : Floors) (x : X) (u : T) :
    layers (W x).before (previous r mask j A W p x u)
      ((W x).embedding (r.token j u)) p.before = history r mask j A W x p.before u := by
  have aux (es : List ℝ) (hs : es <:+ p.before) :
      layers (W x).before (previous r mask j A W p x u)
        ((W x).embedding (r.token j u)) es = history r mask j A W x es u := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have he : es <:+ p.before := (List.suffix_cons _ _).trans hs
      have ed : pastFloors p es.length = es := by
        obtain ⟨w,hw⟩ := he
        simp [pastFloors,← hw]
      rw [history,layers,ih he]
      simp only [previous,ed]
      rfl
  exact aux _ (List.suffix_refl _)

variable {Ξ : Type} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  (p : Floors) (R : Routes (Train I O H Ξ M p) I O H M)

def routed : Train I O H Ξ M p → Branches I C T H M :=
  branches p
    (fun x j => previous r mask j R (independent p) p x)
    (fun x j => parallel r mask j R (independent p) p x)

omit [DecidableEq I] in
theorem routed_states (x : Train I O H Ξ M p) (u : T) :
    Network.state p (independent p x) (routed r mask p R x) r j u =
      history r mask j R (independent p) x p.before u :=
  state_matches r mask j R (independent p) p x u

def independentBody : Train I O H Ξ M p → Branches I C T H M :=
  branches p (fun _ _ _ _ _ _ => 0) (fun _ _ _ => 0)

set_option maxHeartbeats 1600000 in
/-- Earlier layers may alternate banks of attention heads and feed
forward blocks. Parallel heads read the resulting hidden states. -/
theorem routed_training (hp : p.valid) (hr : Allowed r) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    free p W ∧ Regular W (routed r mask p R) ∧ ∀ x, ((W x).metric 0).out = 0 := by
  intro W
  have reg : Regular W (independentBody (I:=I) (O:=O) (H:=H) (C:=C) (T:=T) (M:=M) (Ξ:=Ξ) p) :=
    (trainable (I:=I) (O:=O) (H:=H) (C:=C) (T:=T) (Ξ:=Ξ) (M:=M) p
      (fun _ _ _ _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => .constant 0)
      (fun _ _ => .constant 0)).2.1
  refine ⟨realize_settings p,regular_of_branches p _ ?_,first_out p⟩
  refine ⟨?_,reg.gates,?_,reg.last⟩
  · intro j u n i
    have he (e) (h : e ∈ pastFloors p n) : 0 < e := hp.1 e (List.mem_of_mem_drop h)
    have hs := smooth_history r mask j R W reg hr (pastFloors p n) he
    exact (smooth_run r mask j (R.prior n) hr hs u i).comp contDiff_fst
  intro j i
  have hs := smooth_history r mask j R W reg hr p.before hp.1
  exact smooth_gather r mask j R.parallel hr hs (r.endpoint j) i

open Narrow

def Observable : Prop :=
  let Z := logit p r (independent p) (routed r mask p R)
  IsOpen {x | Function.Injective (jac Z x)} ∧ Dense {x | Function.Injective (jac Z x)}

theorem dimension_bound [Nonempty I] [Nonempty O] [NeZero M] [Fintype C]
    (hp : p.valid) (hr : Allowed r) (x : Train I O H Ξ M p)
    (hi : Function.Injective (jac (logit p r (independent p) (routed r mask p R)) x)) :
    (Fintype.card I+1).choose 2-1 ≤
      Fintype.card C * min (Fintype.card I) (min (M-1) (Fintype.card O-1)) :=
  bottleneck p hp r hr _ _ (routed_training r mask p R hp hr).2.1 x hi

/-- On a common open dense set, the readout is injective and each
earlier query matrix has the exact consecutive-window rank. -/
theorem simultaneous [Fintype C] {d : ℕ} (hp : p.valid) (hr : Allowed r)
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (a : C → ℕ) (order : ∀ j, OrderedCall r (Rotary.planes e freq) j (a j))
    (obs : Observable r mask p R) :
    let W : Train I O H Ξ M p → Weights I O H M := independent p
    let F := routed r mask p R
    ∃ pos : C → ℕ → T, (∀ j, (∀ k < a j, r.rot j (pos j k) = Rotary.planes e freq k) ∧
       (∀ f, r.total j f = (∑ k ∈ range (a j), f (pos j k)) + f (r.endpoint j))) ∧
      let Q (θ : Train I O H Ξ M p) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
        Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i.val) (e.symm k)
      ∃ G : Set (Train I O H Ξ M p), IsOpen G ∧ Dense G ∧ ∀ θ ∈ G,
        Function.Injective (jac (logit p r W F) θ) ∧
        ∀ j, (Q θ j).rank = min (a j) d ∧
          ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by
  intro W F
  obtain ⟨hw,h,_⟩ := routed_training r mask p R hp hr
  obtain ⟨pos,ho,G,op,dense,hG⟩ := from_order e freq hd p hp r W F hw h a order
  obtain ⟨op',dense'⟩ := obs
  refine ⟨pos,ho,_,op.inter op',dense.inter_of_isOpen_left dense' op,?_⟩
  exact fun θ hθ => ⟨hθ.2,hG θ hθ.1⟩

abbrev Model (I O H Ξ : Type) (M : ℕ) (p : Floors)
    [Fintype I] [Fintype O] [Fintype H] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] :=
  Routes (Train I O H Ξ M p) I O H M

variable {d q ν : ℕ} [NeZero d] [NeZero q]

theorem distinct_visibility (hd : 3 ≤ d) (hm : 2*d ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (ι : Alphabet d ↪ O) (U : ℕ → Mat (ZMod d)) (hu : ∀ k, U k * (U k)ᵀ = 1)
    (m : Mask (Probe d) (Position d)) (P : Model (ZMod d) O H Ξ M p) :
    Observable (distinct p ι ν (forSymbol ν p.tied U) U) m p P := by
  let r := distinct p ι ν (forSymbol ν p.tied U) U
  have hr : Allowed r := distinct_allowed p ι ν (by omega) _ _
  obtain ⟨hw,h,_⟩ := routed_training r m p P hp hr
  have ha (k) : forSymbol ν p.tied U k * (forSymbol ν p.tied U k)ᵀ = 1 := by
    cases k <;> exact hu _
  exact distinct_generic p ι ν _ U hd hm hp ha _ _ hw (Network.analytic p _ hp hr h)

theorem cyclic_visibility (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (U : ℕ → Mat (ZMod d)) (hu : rotations d U)
    (m : Mask (Probe d) (Slot (ZMod d))) (P : Model (ZMod d) (Option (ZMod d)) H Ξ M p) :
    Observable (repeatPanel (cyclicLayout d ν hd p.tied U)) m p P := by
  have hv : (cyclicLayout d ν hd p.tied U).valid :=
    schedule_valid _ (by omega) _ _ Fin.val_injective (by intro i; have := i.isLt; omega) _ hu
  obtain ⟨hw,h,_⟩ := routed_training _ m p P hp (repeat_allowed _ hv)
  exact cyclic_network p hd hm hn U hu hp _ _ hw (Network.analytic p _ hp (repeat_allowed _ hv) h)

theorem anchor_visibility (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν) (hp : p.valid)
    (U : ℕ → Mat (Feature q)) (hu : rotations q U)
    (m : Mask (Option (Fin (q/2+1))) (Slot (ZMod q)))
    (P : Model (Feature q) (Option (ZMod q)) H Ξ M p) :
    Observable (repeatPanel (anchorLayout q ν hq p.tied U)) m p P := by
  have hv : (anchorLayout q ν hq p.tied U).valid :=
    schedule_valid _ (by omega) _ _ anchor_inj (by rintro (_|j) <;> simp [anchorOrder]; omega) _ hu
  obtain ⟨hw,h,_⟩ := routed_training _ m p P hp (repeat_allowed _ hv)
  exact anchor_network p hq hm hn U hu hp _ _ hw (Network.analytic p _ hp (repeat_allowed _ hv) h)

end PLDR.Metric.Network.Routing
