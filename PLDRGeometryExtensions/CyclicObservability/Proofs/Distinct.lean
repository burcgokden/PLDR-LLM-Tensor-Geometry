module
public import Proofs.Network

/-! Distinct keys and probes. Padding is an actual input symbol with
an embedding and a rotated query, key and value at each occurrence.
Extra vocabulary columns disappear on centering the selected logits. -/
@[expose] public section
noncomputable section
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
  total j f := (∑ u ∈ range ν, f (.inl u)) +
    (∑ i, f (.inr (.inl i))) + ∑ a ∈ included p.tied j, f (.inr (.inr a))

def embed (E : Matrix (Fin M) (Symbol d) ℝ) : O → Fin M → ℝ :=
  Function.extend ι (fun i m => scatter (fun u => E m u) i) 0

omit [NeZero d] in
@[simp] theorem embed_pad (E : Matrix (Fin M) (Symbol d) ℝ) :
    embed ι E (ι (.inl none)) = 0 := by
  rw [embed,ι.injective.extend_apply]
  rfl

omit [NeZero d] in
@[simp] theorem embed_name (E : Matrix (Fin M) (Symbol d) ℝ) (k : Symbol d) :
    embed ι E (ι (name k)) = Eᵀ k := by
  rw [embed,ι.injective.extend_apply]
  cases k <;> rfl

def injectKeys (E : Matrix (Fin M) (Symbol d) ℝ) : Matrix (Fin M) (ZMod d) ℝ :=
  Matrix.of fun m i => E m (.inl i)

theorem inject_sum (E : Matrix (Fin M) (Symbol d) ℝ) (j : Probe d) (y : ZMod d → ℝ) :
    Eᵀ (.inr j) + injectKeys E *ᵥ y = E *ᵥ Sum.elim y (Pi.single j 1) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_sum_type,injectKeys,Pi.single_apply,mul_ite,add_comm]

variable [Fintype H] (b : Branches (ZMod d) (Probe d) (Position d) H M)

set_option maxHeartbeats 1600000 in
theorem distinct_raw (hp : p.valid) (E : Matrix (Fin M) (Symbol d) ℝ)
    (ho : Eᵀ * E = 1) (hc : ∀ k, ∑ i, E i k = 0)
    (Q K V : Matrix (ZMod d) (Fin M) ℝ) (j : Probe d) (L : Mat (ZMod d)) (s : ℝ) :
    let w := setting (H:=H) p pickMask (embed ι E) Q K V 0 (injectKeys E)
    let r := distinct p ι ν R S
    removeMean (fun i => raw p w b r j (s • L) (ι i)) =
      decoder E [] p.metric p.tied p.δ p.e p.f 1 ν R Q K V j L s := by
  intro w r
  have tot (f : Position d → ℝ) : r.total j f = (∑ u ∈ range ν, f (.inl u)) +
      (∑ i, f (.inr (.inl i))) + ∑ a ∈ included p.tied j, f (.inr (.inr a)) := rfl
  have st (u) : state p w b r j u = embed ι E (r.token j u) := by
    apply state_set _ _ _ hp
    cases u with
    | inl k => exact Or.inl (embed_pad ι E)
    | inr k => change unitOrZero (embed ι E (ι (name k)))
               rw [embed_name]
               exact column_unit E ho hc _
  have z (a : ℕ) : state p w b r j (.inl a) = 0 := (st _).trans (embed_pad ι E)
  have f (u) : state p w b r j (.inr u) = Eᵀ u := (st _).trans (embed_name ι E u)
  have q0 (a : ℕ) : query p w b r j (.inl a) = 0 := by
    rw [query,z]; simp [w,setting]
  have q (u) : query p w b r j (.inr u) = encode E [] Q R u := by
    rw [query,f]; simp [w,setting,r,distinct,encode,stack]
  have g : gram p w b r j = nativeD p.tied j (encode E [] Q R) := by
    ext i k
    simp only [gram,Matrix.of_apply,tot,q0,q]
    simp [nativeD,Matrix.sum_apply,vecMulVec]
  let a := scores p.metric p.tied p.δ (1 / Real.sqrt d) (encode E [] Q R (.inr j))
    pickMask (nativeD p.tied j (encode E [] Q R)) L s
  have sc : score p w b r j (s • L) = a := by
    rw [show score p w b r j (s • L) = _ from score_set p b r hp _ _ _ _ _ _ _ j _]
    change (fun k => _ * ∑ i, query p w b r j (.inr (.inr j)) i *
      entry p.metric p.tied (pickMask i k) p.δ k (gram p w b r j i + s • L i)) = a
    simp only [ZMod.card,q,g]
    rfl
  let u := nativeScore p.metric p.tied p.δ j (encode E [] Q R) (encode E [] K R) L s
  have m0 (k : ℕ) : mass p w b r j a (.inl k) = 1 := by
    rw [mass,key,z]; simp [w,setting]
  have m (k) : mass p w b r j a (.inr k) = Real.exp (u k) := by
    rw [mass,key,f]; simp [w,setting,r,distinct,u,nativeScore,encode,stack,a]
  have v0 (k : ℕ) : value p w b r j (.inl k) = 0 := by
    rw [value,z]; simp [w,setting]
  have v (k) : value p w b r j (.inr k) = encode E [] V (fun _ => 1) k := by
    rw [value,f]; simp [w,setting,encode,stack]
  have h : head p w b r j a = attended ν p.tied j u (encode E [] V (fun _ => 1)) := by
    funext i
    simp only [head,tot,m0,m,v0,v]
    simp [attended,add_comm,add_left_comm,add_assoc]
  have out : hidden p w b r j (s • L) =
      E *ᵥ Sum.elim (attended ν p.tied j u (encode E [] V (fun _ => 1))) (Pi.single j 1) := by
    rw [hidden,sc,h,show r.endpoint j = .inr (.inr j) from rfl,f]
    exact inject_sum E j _
  unfold decoder
  apply congrArg removeMean
  funext i
  rw [show raw p w b r j (s • L) (ι i) = _ from raw_set p b r _ _ _ _ _ _ _ _ _ _,out]
  rcases i with (_|i)|i
  · rw [embed_pad,zero_dotProduct]
    rfl
  · rw [show embed ι E (ι (.inl (some i))) = _ from embed_name ι E (.inl i)]
    rfl
  · rw [show embed ι E (ι (.inr i)) = _ from embed_name ι E (.inr i)]
    rfl

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype O]

theorem distinct_generic (hd : 3 ≤ d) (hm : 2*d ≤ M) (hp : p.valid)
    (hr : ∀ k, R k * (R k)ᵀ = 1)
    (W : Θ → Weights (ZMod d) O H M) (F : Θ → Branches (ZMod d) (Probe d) (Position d) H M)
    (hw : free p W)
    (ha : ∀ u θ, AnalyticAt ℝ (logit p (distinct p ι ν R S) W F u) (θ,0)) :
    let A := logit p (distinct p ι ν R S) W F
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by
  intro A
  apply generic_extension hd hm [] p.metric (by simp) hp.2.1 hp.2.2.1 p.tied p.δ p.e p.f 1
    hp.2.2.2.1 hp.2.2.2.2.1 ν R hr A ha ι
  intro E ho hc Q K V
  obtain ⟨θ,hθ⟩ := hw pickMask (embed ι E) Q K V 0 (injectKeys E)
  refine ⟨θ,fun j L s => ?_⟩
  let x := raw p (W θ) (F θ) (distinct p ι ν R S) j (s • L)
  have eq : removeMean (fun i => x (ι i)) =
      decoder E [] p.metric p.tied p.δ p.e p.f 1 ν R Q K V j L s := by
    unfold x
    rw [hθ]
    exact distinct_raw p ι ν R S (F θ) hp E ho hc Q K V j L s
  refine ⟨(∑ i, x (ι i)) / Fintype.card (Alphabet d) - (∑ i, x i) / Fintype.card O,?_⟩
  intro i
  rw [← eq]
  change removeMean x (ι i) = _
  unfold removeMean
  ring

end PLDR.Metric.Network
