module

public import Proofs.Embedding

/-! One set of shared input maps, the native Gram, attention over the
padding, keys and visible probes, two suffix normalizations and a readout
using the embedding columns. Token positions are grouped by role. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Readout
open Matrix Wires Filter Topology Panel Visible Finset

abbrev Probe (d : ℕ) := Fin (d/2+1)
abbrev Symbol (d : ℕ) := ZMod d ⊕ Probe d

variable {d M : ℕ} [NeZero d]

def included (t : Bool) (j : Probe d) := if t then Iic j else {j}

def nativeD (t : Bool) (j : Probe d) (Q : Symbol d → ZMod d → ℝ) : Mat (ZMod d) :=
  (∑ i, vecMulVec (Q (.inl i)) (Q (.inl i))) +
  ∑ p ∈ included t j, vecMulVec (Q (.inr p)) (Q (.inr p))

def nativeScore (es : List ℝ) (t : Bool) (δ : ℝ) (j : Probe d)
    (Q K : Symbol d → ZMod d → ℝ) (L : Mat (ZMod d)) (s : ℝ) (k : Symbol d) :=
  K k ⬝ᵥ scores es t δ (1/Real.sqrt d) (Q (.inr j)) pickMask (nativeD t j Q) L s

def attended (ν : ℕ) (t : Bool) (j : Probe d) (u : Symbol d → ℝ)
    (V : Symbol d → ZMod d → ℝ) (i : ZMod d) :=
  ((∑ a, Real.exp (u (.inl a)) * V (.inl a) i) +
    ∑ p ∈ included t j, Real.exp (u (.inr p)) * V (.inr p) i) /
    (ν + (∑ p ∈ included t j, Real.exp (u (.inr p))) + ∑ a, Real.exp (u (.inl a)))

def encode (E : Matrix (Fin M) (Symbol d) ℝ) (bs : List ℝ) (P : Matrix (ZMod d) (Fin M) ℝ)
    (R : Symbol d → Mat (ZMod d)) (u : Symbol d) :=
  R u *ᵥ P *ᵥ stack bs (Eᵀ u)

def decoder (E : Matrix (Fin M) (Symbol d) ℝ) (bs es : List ℝ) (t : Bool)
    (δ e f ρ : ℝ) (ν : ℕ) (R : Symbol d → Mat (ZMod d))
    (Q K V : Matrix (ZMod d) (Fin M) ℝ) (j : Probe d) (L : Mat (ZMod d)) (s : ℝ) :=
  let u := nativeScore es t δ j (encode E bs Q R) (encode E bs K R) L s
  let y := attended ν t j u (encode E bs V (fun _ => 1))
  let v : Symbol d → ℝ := Sum.elim y (Pi.single j ρ)
  removeMean (scatter (Eᵀ *ᵥ unitGain f (unitGain e (E *ᵥ v))))

def query (x : ZMod d → ℝ) (h : ℝ) : Symbol d → ZMod d → ℝ :=
  Sum.elim (fun _ => 0) (fun p => h • active x p)

def keyed : Symbol d → ZMod d → ℝ := Sum.elim (fun i => Pi.single i 1) (fun _ => 0)

theorem native_gram (x : ZMod d → ℝ) (h : ℝ) (t : Bool) (j : Probe d) :
    nativeD t j (query x h) = h^2 • gram x t j := by
  have eq : included t j = univ.filter (fun k => if t then k ≤ j else k = j) := by
    ext k
    cases t <;> simp [included]
  ext i a
  rw [nativeD,eq,Finset.sum_filter]
  simp [gram,query,vecMulVec,Matrix.sum_apply,Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc,sq]
  apply sum_congr rfl
  intro k _
  by_cases sel : (if t then k ≤ j else k = j) <;> simp [sel]

theorem native_score (es : List ℝ) (t : Bool) (δ : ℝ) (j : Probe d)
    (x : ZMod d → ℝ) (h : ℝ) (L : Mat (ZMod d)) (s : ℝ) :
    nativeScore es t δ j (query x h) keyed L s =
      Sum.elim (scores es t δ (h/Real.sqrt d) (active x j) pickMask (h^2 • gram x t j) L s)
        (fun _ => 0) := by
  funext k
  rcases k with i|p
  · simp [nativeScore,keyed,native_gram]
    simp only [scores,query,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring
  · simp [nativeScore,keyed]

theorem native_weights (ν : ℕ) (t : Bool) (j : Probe d) (z : ZMod d → ℝ) :
    attended ν t j (Sum.elim z (fun _ => 0)) keyed =
      fun i => Real.exp (z i) / weight (padding ν t j) z := by
  have e : (ν:ℝ) + (included t j).card = padding ν t j := by
    cases t <;> simp [included,padding,Fin.card_Iic]
  funext i
  simp [attended,keyed,weight,e,Pi.single_apply,mul_ite]


theorem build (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (t : Bool) (δ e f ρ : ℝ)
    (he : 0 < e) (hf : 0 < f) (ν : ℕ) (R : Symbol d → Mat (ZMod d))
    (hr : ∀ k, R k * (R k)ᵀ = 1) (x : ZMod d → ℝ) :
    ∃ E : Matrix (Fin M) (Symbol d) ℝ, Eᵀ * E = 1 ∧ (∀ k, ∑ i, E i k = 0) ∧
    ∀ h : ℝ, ∃ Q K V : Matrix (ZMod d) (Fin M) ℝ, ∀ j L s,
      decoder E bs es t δ e f ρ ν R Q K V j L s =
        witnessLogits x es t δ ν ((1+f)/M) ((1+f)*ρ^2/M + f*e)
          (fun p => Pi.single p ρ) h j L s := by
  obtain ⟨E,hE,hc,fit⟩ := shared_maps hd hm bs hbs
  refine ⟨E,hE,hc,fun h => ?_⟩
  obtain ⟨Q,hQ⟩ := fit R hr (query x h)
  obtain ⟨K,hK⟩ := fit R hr keyed
  obtain ⟨V,hV⟩ := fit (fun _ => 1) (by simp) keyed
  have q : encode E bs Q R = query x h := funext hQ
  have k : encode E bs K R = keyed := funext hK
  have v : encode E bs V (fun _ => 1) = keyed := funext hV
  refine ⟨Q,K,V,fun j L s => ?_⟩
  simp only [decoder,q,k,v,native_score,native_weights]
  have hpad : 0 < padding ν t j := by unfold padding; split <;> positivity
  have arg := tied_identity (M:=M) (by omega) E hE hc e f (padding ν t j) he hf hpad
    (scores es t δ (h / Real.sqrt d) (active x j) pickMask (h^2 • gram x t j) L s) (Pi.single j ρ)
  have sq : ∑ i, (Pi.single j ρ i)^2 = ρ^2 := by simp [Pi.single_apply,ite_pow]
  rw [sq] at arg
  exact arg

theorem native_witness (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1) :
    ∃ E : Matrix (Fin M) (Symbol d) ℝ, Eᵀ * E = 1 ∧ (∀ k, ∑ i, E i k = 0) ∧
    ∃ Q K V : Matrix (ZMod d) (Fin M) ℝ, ∀ L ∈ space (ZMod d),
      (∀ j i, DifferentiableAt ℝ (fun s => decoder E bs es t δ e f ρ ν R Q K V j L s i) 0) ∧
      ((∀ j i, deriv (fun s => decoder E bs es t δ e f ρ ν R Q K V j L s i) 0 = 0) →
        L = 0) := by
  have hM : 0 < M := by omega
  let x := fun i : ZMod d => (i.val : ℝ)
  have hx : Function.Injective x := fun _ _ h => ZMod.val_injective d (Nat.cast_injective h)
  let h := fun n : ℕ => 1/((n:ℝ)+1)
  have hs : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨E,ho,hc,hbuild⟩ := build hd hm bs es hbs t δ e f ρ he hf ν R hr x
  obtain ⟨n,hn⟩ := (visible_logits hd x hx es hne hes t δ ν
    (a:=(1+f)/M) (b:=(1+f)*ρ^2/M + f*e) (by positivity) (by positivity)
    (fun p => Pi.single p ρ) h (fun n => by unfold h; positivity) hs).exists
  obtain ⟨Q,K,V,eq⟩ := hbuild (h n)
  refine ⟨E,ho,hc,Q,K,V,?_⟩
  simp only [eq]
  exact hn

end PLDR.Metric.Readout
