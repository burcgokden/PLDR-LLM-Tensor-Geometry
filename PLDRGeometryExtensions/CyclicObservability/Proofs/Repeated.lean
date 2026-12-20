module
public import Proofs.Network
/-! Consecutive repeated symbols. At one head the value coordinates
belong to a proper subset of the feature indices. The output matrix
selects those coordinates and sends them to the embedding columns. -/
@[expose] public section
noncomputable section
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

def frame (E : Matrix (Fin M) A ℝ) (u : Option A) : Fin M → ℝ :=
  Option.elim u 0 (fun i => Eᵀ i)

def embedValue (ι : A ↪ I) (V : Matrix A (Fin M) ℝ) : Matrix I (Fin M) ℝ :=
  Matrix.of (Function.extend ι (fun i => V i) 0)

def selectValue (ι : A ↪ I) : Matrix A I ℝ := Matrix.of fun i => Pi.single (ι i) 1

omit [DecidableEq A] [Fintype A] in
theorem select_value (ι : A ↪ I) (x : I → ℝ) (i : A) :
    (selectValue ι *ᵥ x) i = x (ι i) := by
  simp [selectValue,mulVec]

omit [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype I] in
theorem embed_value (ι : A ↪ I) (V : Matrix A (Fin M) ℝ) (x : Fin M → ℝ) (i : A) :
    (embedValue ι V *ᵥ x) (ι i) = (V *ᵥ x) i := by
  simp [mulVec,embedValue,ι.injective.extend_apply]

omit [Fintype I] [DecidableEq I] in
theorem skip_state (E : Matrix (Fin M) A ℝ) (j : C) :
    frame E (r.endpoint j) = E *ᵥ skip r j := by
  funext k
  unfold skip
  cases r.endpoint j <;> simp [frame,mulVec,dotProduct,mul_ite]

def initial (p : Floors) : Floors := {p with before := []}

variable [Fintype H] (b : Branches I C (Slot A) H M)

set_option maxHeartbeats 3200000 in
theorem repeat_logit (hp : p.valid) (ι : A ↪ I) (B : I → I → Bool)
    (P : Params I A M) (ho : P.1ᵀ * P.1 = 1) (hc : ∀ k, ∑ i, P.1 i k = 0)
    (j : C) (L : Mat I) :
    let w := setting (H:=H) p B (frame P.1) P.2.1 P.2.2.2.1
      (embedValue ι P.2.2.2.2) P.2.2.1 (P.1 * selectValue ι)
    removeMean (raw p w b (repeatPanel r) j L) =
      fun i => native r (initial p) M B (j,i) (P,L) := by
  intro w
  let a := repeatPanel r
  let p₀ := initial p
  have tot (f : Slot A → ℝ) : a.total j f =
      (∑ k ∈ range (r.padding j), f (.inl k)) +
      ∑ i, (f (.inr (i,false)) + if r.repeated j i then f (.inr (i,true)) else 0) := rfl
  have st (u) : state p w b a j u = frame P.1 (a.token j u) := by
    apply state_set _ _ _ hp
    cases u with
    | inl k => exact Or.inl rfl
    | inr k => exact column_unit P.1 ho hc _
  have e : a.token j (a.endpoint j) = r.endpoint j := by
    cases hj : r.endpoint j <;> simp [a,repeatPanel,hj]
  have e' : a.rot j (a.endpoint j) = lastRot r j := by
    cases hj : r.endpoint j <;> simp [a,repeatPanel,hj,lastRot]
  have q (u) : query p w b a j u = a.rot j u *ᵥ Reuse.query p₀ P (a.token j u) := by
    rw [query,st]
    cases a.token j u <;> simp [w,setting,frame,Reuse.query,Reuse.state,p₀,initial,stack]
  have g : gram p w b a j = Reuse.gram r (Reuse.query p₀ P) j := by
    ext i k
    simp only [gram,Matrix.of_apply,tot,q]
    simp [a,repeatPanel,Reuse.gram,Matrix.sum_apply,vecMulVec,← mulVec_mulVec]
    apply sum_congr rfl
    intro x _
    split <;> rfl
  have sc : score p w b a j L = Reuse.score r p₀ B P L j := by
    rw [show score p w b a j L = _ from score_set p b a hp _ _ _ _ _ _ _ j _]
    change (fun k => _ * ∑ i, query p w b a j (a.endpoint j) i *
      entry p.metric p.tied (B i k) p.δ k (gram p w b a j i + L i)) = _
    simp only [q,e,e',g]
    rfl
  let z := Reuse.score r p₀ B P L j
  let u := weights r p₀ P j z
  have mz (k : ℕ) : mass p w b a j z (.inl k) = 1 := by
    rw [mass,key,st]
    simp [a,repeatPanel,w,setting,frame]
  have mp (i : A) :
      mass p w b a j z (.inr (i,false)) +
      (if r.repeated j i then mass p w b a j z (.inr (i,true)) else 0) = u i := by
    simp only [mass,key,st]
    simp [a,repeatPanel,w,setting,frame,u,weights,Reuse.key,Reuse.state,p₀,initial,stack,
      ← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  have vz (k : ℕ) : value p w b a j (.inl k) = 0 := by
    rw [value,st]
    simp [a,repeatPanel,w,setting,frame]
  have vp (i k : A) (t : Bool) :
      value p w b a j (.inr (i,t)) (ι k) = Reuse.value p₀ P i k := by
    rw [value,st]
    simp [a,repeatPanel,w,setting,frame,embed_value,Reuse.value,Reuse.state,p₀,initial,stack]
  have mass_eq : a.total j (mass p w b a j z) = total (r.padding j) u := by
    rw [tot]
    simp only [mp,mz]
    simp [total]
  have num (k : A) : a.total j (fun t =>
      mass p w b a j z t * value p w b a j t (ι k)) =
      ∑ i, u i * Reuse.value p₀ P i k := by
    rw [tot]
    simp only [vz,Pi.zero_apply,mul_zero,sum_const_zero,zero_add,vp]
    apply sum_congr rfl
    intro i _
    rw [← mp]
    split <;> ring
  have h : hidden p w b a j L = P.1 *ᵥ mix r p₀ P j u := by
    rw [hidden,st,e,skip_state,sc]
    change _ + (P.1 * selectValue ι) *ᵥ head p w b a j z = _
    rw [← mulVec_mulVec,← mulVec_add]
    apply congrArg (Matrix.mulVec P.1)
    funext k
    rw [Pi.add_apply,select_value,head,num,mass_eq]
    rfl
  change removeMean (raw p w b a j L) = Reuse.read p₀ P.1 (mix r p₀ P j u)
  unfold Reuse.read
  apply congrArg removeMean
  funext i
  rw [show raw p w b a j L i = _ from raw_set p b a _ _ _ _ _ _ _ _ _ _,h]
  cases i with
  | none => exact zero_dotProduct _
  | some k => rfl

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype C] [Nonempty I]

theorem repeat_generic (hr : r.valid) (hp : p.valid) (hm : 1 + Fintype.card A ≤ M)
    (ι : A ↪ I) (v : C → I → ℝ) (B : I → I → Bool)
    (h : ∀ s : Setup I A C, valid s → s.coord = ι →
      Dense {h | Function.Injective (jac (output s v B) h)})
    (W : Θ → Weights I (Option A) H M) (F : Θ → Branches I C (Slot A) H M)
    (hw : free p W) (ha : ∀ u θ, AnalyticAt ℝ (logit p (repeatPanel r) W F u) (θ,0)) :
    let Z := logit p (repeatPanel r) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by
  intro Z
  have h₀ : (initial p).valid := ⟨by simp [initial],hp.2⟩
  obtain ⟨s,hs,hc,hP⟩ := realize r (initial p) hr h₀ hm ι v B
  obtain ⟨t,ht⟩ := (h s hs hc).nonempty
  obtain ⟨P,ho,hE,he⟩ := hP t
  obtain ⟨θ,hθ⟩ := hw B (frame P.1) P.2.1 P.2.2.2.1
    (embedValue ι P.2.2.2.2) P.2.2.1 (P.1 * selectValue ι)
  have eq (u : C × Option A) (L : Mat I) : Z u (θ,L) = output s v B u (t,L) := by
    rw [← he]
    unfold Z logit
    dsimp only
    rw [hθ]
    exact congrFun (repeat_logit r p (F θ) hp ι B P ho hE u.1 L) u.2
  apply generic_jac _ ha θ
  have e : jac Z θ = jac (output s v B) t := by
    ext L u
    have a := line_derivative Z ha θ L u
    simp only [eq] at a
    exact a.unique (line_derivative _ (analytic_output s v B hs) t L u)
  rw [e]
  exact ht

open Narrow
variable {d q ν : ℕ} [NeZero d] [NeZero q]

theorem cyclic_network (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (ZMod d)) (hr : rotations d R) (hp : p.valid)
    (W : Θ → Weights (ZMod d) (Option (ZMod d)) H M)
    (F : Θ → Branches (ZMod d) (Probe d) (Slot (ZMod d)) H M)
    (hw : free p W) (ha : ∀ u θ,
      AnalyticAt ℝ (logit p (repeatPanel (cyclicLayout d ν hd p.tied R)) W F u) (θ,0)) :
    let Z := logit p (repeatPanel (cyclicLayout d ν hd p.tied R)) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by
  let x (i : ZMod d) := (i.val : ℝ)
  have hx : Function.Injective x := fun _ _ h => ZMod.val_injective d (Nat.cast_injective h)
  exact repeat_generic _ p (schedule_valid _ (by omega) _ _ Fin.val_injective
    (by intro i; have := i.isLt; omega) _ hr) hp (by simpa [ZMod.card] using hm)
    (Function.Embedding.refl _) (active x) pickMask
    (fun s hs hc => (cyclic_output hd x hx s hs hc).2) W F hw ha

theorem anchor_network (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (Feature q)) (hr : rotations q R) (hp : p.valid)
    (W : Θ → Weights (Feature q) (Option (ZMod q)) H M)
    (F : Θ → Branches (Feature q) (Option (Fin (q/2+1))) (Slot (ZMod q)) H M)
    (hw : free p W) (ha : ∀ u θ,
      AnalyticAt ℝ (logit p (repeatPanel (anchorLayout q ν hq p.tied R)) W F u) (θ,0)) :
    let Z := logit p (repeatPanel (anchorLayout q ν hq p.tied R)) W F
    IsOpen {θ | Function.Injective (jac Z θ)} ∧ Dense {θ | Function.Injective (jac Z θ)} := by
  let x (i : ZMod q) := (i.val : ℝ)
  have hx : Function.Injective x := fun _ _ h => ZMod.val_injective q (Nat.cast_injective h)
  exact repeat_generic _ p (schedule_valid _ (by omega) _ _ anchor_inj
    (by rintro (_|j) <;> simp [anchorOrder]; omega) _ hr) hp (by simpa [ZMod.card] using hm)
    ⟨some,Option.some_injective _⟩ (narrowProbe x) narrowMask
    (fun s hs hc => (anchor_output hq x hx s hs hc).2) W F hw ha

end PLDR.Metric.Network
