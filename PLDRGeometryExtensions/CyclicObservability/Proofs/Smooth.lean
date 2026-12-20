module

public import Proofs.Native

/-! Real analyticity of the explicit cyclic decoder with free embeddings
and shared query, key and value matrices. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Readout
open Matrix Wires Filter Topology Panel Visible Finset
open scoped Matrix.Norms.Elementwise ContDiff

variable {X I B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I] [Fintype B]
  {x : X} {d M : ℕ} [NeZero d]

theorem smooth_mean {u : X → I → ℝ} (h : ∀ i, ContDiffAt ℝ ω (fun y => u y i) x)
    (i : I) : ContDiffAt ℝ ω (fun y => removeMean (u y) i) x :=
  (h i).sub ((ContDiffAt.sum (s:=univ) (fun j _ => h j)).div_const _)

theorem smooth_normal {u : X → I → ℝ} (h : ∀ i, ContDiffAt ℝ ω (fun y => u y i) x)
    (e : ℝ) (he : 0 < e) (i : I) : ContDiffAt ℝ ω (fun y => unitGain e (u y) i) x := by
  have p := smooth_mean h
  have a := ((ContDiffAt.sum (s:=univ) (fun j _ => (p j).pow 2)).div_const
    (Fintype.card I : ℝ)).add (contDiffAt_const (c:=e))
  have pos : 0 < (∑ j, removeMean (u x) j ^ 2) / (Fintype.card I : ℝ) + e := by positivity
  exact (p i).div (a.sqrt pos.ne') (Real.sqrt_pos.mpr pos).ne'

theorem smooth_stack {u : X → I → ℝ} (h : ∀ i, ContDiffAt ℝ ω (fun y => u y i) x)
    (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (i : I) :
    ContDiffAt ℝ ω (fun y => stack es (u y) i) x := by
  induction es generalizing i with
  | nil => exact h i
  | cons e es ih =>
    exact smooth_normal (u:=fun y => stack es (u y)) (ih (fun k hk => he k (by simp [hk])))
      e (he e (by simp)) i

theorem smooth_entry {u : X → I → ℝ} (h : ∀ i, ContDiffAt ℝ ω (fun y => u y i) x)
    (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (t y : Bool) (δ : ℝ) (i : I) :
    ContDiffAt ℝ ω (fun z => entry es t y δ i (u z)) x := by
  have a (r : ℝ) : ContDiffAt ℝ ω (fun z => activation (stack es (u z) i+r)) x := by
    have v := (smooth_stack h es he i).add (contDiffAt_const (c:=r))
    exact (v.pow 2).div (contDiffAt_const.add v.neg.exp) (by dsimp; positivity)
  cases t <;> cases y
  · exact ((a 0).add contDiffAt_const).sub contDiffAt_const
  · exact ((a 1).add contDiffAt_const).sub contDiffAt_const
  · exact contDiffAt_const
  · exact (a 1).add contDiffAt_const

omit [Fintype B] in
theorem smooth_multiply {A : X → Matrix B I ℝ} {u : X → I → ℝ}
    (ha : ∀ i j, ContDiffAt ℝ ω (fun y => A y i j) x)
    (h : ∀ i, ContDiffAt ℝ ω (fun y => u y i) x)
    (i : B) : ContDiffAt ℝ ω (fun y => (A y *ᵥ u y) i) x :=
  ContDiffAt.sum (s:=univ) (fun j _ => (ha i j).mul (h j))

theorem smooth_encode {E : X → Matrix (Fin M) (Symbol d) ℝ}
    {P : X → Matrix (ZMod d) (Fin M) ℝ}
    (hE : ∀ i j, ContDiffAt ℝ ω (fun y => E y i j) x)
    (hP : ∀ i j, ContDiffAt ℝ ω (fun y => P y i j) x)
    (bs : List ℝ) (hb : ∀ e ∈ bs, 0 < e) (R : Symbol d → Mat (ZMod d)) (k : Symbol d)
    (i : ZMod d) : ContDiffAt ℝ ω (fun y => encode (E y) bs (P y) R k i) x := by
  have a := smooth_stack (u:=fun y => (E y)ᵀ k) (fun i => hE i k) bs hb
  have b := smooth_multiply hP (u:=fun y => stack bs ((E y)ᵀ k)) a
  exact smooth_multiply (A:=fun _ => R k) (fun _ _ => contDiffAt_const)
    (u:=fun y => P y *ᵥ stack bs ((E y)ᵀ k)) b i

variable {Q K V : X → Symbol d → ZMod d → ℝ} {L : X → Mat (ZMod d)}

theorem smooth_gram (hQ : ∀ k i, ContDiffAt ℝ ω (fun y => Q y k i) x)
    (t : Bool) (j : Probe d) (i a : ZMod d) :
    ContDiffAt ℝ ω (fun y => nativeD t j (Q y) i a) x := by
  simp only [nativeD,Matrix.add_apply,Matrix.sum_apply,vecMulVec,of_apply]
  exact (ContDiffAt.sum (s:=univ) (fun k _ => (hQ (.inl k) i).mul (hQ (.inl k) a))).add
    (ContDiffAt.sum (s:=included t j) (fun k _ => (hQ (.inr k) i).mul (hQ (.inr k) a)))

theorem smooth_score (hQ : ∀ k i, ContDiffAt ℝ ω (fun y => Q y k i) x)
    (hK : ∀ k i, ContDiffAt ℝ ω (fun y => K y k i) x)
    (hL : ∀ i j, ContDiffAt ℝ ω (fun y => L y i j) x)
    (es : List ℝ) (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ) (j : Probe d) (k : Symbol d) :
    ContDiffAt ℝ ω (fun y => nativeScore es t δ j (Q y) (K y) (L y) 1 k) x := by
  have a (i l) := smooth_entry (u:=fun y => nativeD t j (Q y) i + (1:ℝ) • L y i)
    (fun b => by simpa using! (smooth_gram hQ t j i b).add (hL i b))
    es he t (pickMask i l) δ l
  apply ContDiffAt.sum
  intro l _
  apply (hK k l).mul
  exact contDiffAt_const.mul (ContDiffAt.sum (s:=univ)
    (fun i _ => (hQ (.inr j) i).mul (a i l)))

theorem smooth_attend {u : X → Symbol d → ℝ}
    (hu : ∀ k, ContDiffAt ℝ ω (fun y => u y k) x)
    (hv : ∀ k i, ContDiffAt ℝ ω (fun y => V y k i) x)
    (ν : ℕ) (t : Bool) (j : Probe d) (i : ZMod d) :
    ContDiffAt ℝ ω (fun y => attended ν t j (u y) (V y) i) x := by
  have a := (ContDiffAt.sum (s:=univ) (fun k _ => (hu (.inl k)).exp.mul (hv (.inl k) i))).add
    (ContDiffAt.sum (s:=included t j) (fun k _ => (hu (.inr k)).exp.mul (hv (.inr k) i)))
  have b := ((contDiffAt_const (c:=(ν:ℝ))).add (ContDiffAt.sum (s:=included t j)
    (fun k _ => (hu (.inr k)).exp))).add
    (ContDiffAt.sum (s:=univ) (fun k _ => (hu (.inl k)).exp))
  exact a.div b (by dsimp; positivity)


abbrev Parameters (d M : ℕ) :=
  Matrix (Fin M) (Symbol d) ℝ × Matrix (ZMod d) (Fin M) ℝ ×
    Matrix (ZMod d) (Fin M) ℝ × Matrix (ZMod d) (Fin M) ℝ

abbrev Observed (d : ℕ) := Probe d × (Option (ZMod d) ⊕ Probe d)

def responseFamily (M : ℕ) (bs es : List ℝ) (t : Bool) (δ e f ρ : ℝ) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (w : Observed d)
    (z : Parameters d M × Mat (ZMod d)) :=
  decoder z.1.1 bs es t δ e f ρ ν R z.1.2.1 z.1.2.2.1 z.1.2.2.2 w.1 z.2 1 w.2

theorem analytic_family (M : ℕ) (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e)
    (hes : ∀ e ∈ es, 0 < e) (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f)
    (ν : ℕ) (R : Symbol d → Mat (ZMod d)) (w : Observed d) (z : Parameters d M × Mat (ZMod d)) :
    AnalyticAt ℝ (responseFamily M bs es t δ e f ρ ν R w) z := by
  let E := fun y : Parameters d M × Mat (ZMod d) => y.1.1
  let Q := fun y : Parameters d M × Mat (ZMod d) => encode (E y) bs y.1.2.1 R
  let K := fun y : Parameters d M × Mat (ZMod d) => encode (E y) bs y.1.2.2.1 R
  let V := fun y : Parameters d M × Mat (ZMod d) => encode (E y) bs y.1.2.2.2 (fun _ => 1)
  have hE (i j) : ContDiffAt ℝ ω (fun y : Parameters d M × Mat (ZMod d) => E y i j) z := by unfold E; fun_prop
  have hQ := smooth_encode hE (P:=fun y : Parameters d M × Mat (ZMod d) => y.1.2.1) (by intros; fun_prop) bs hbs R
  have hK := smooth_encode hE (P:=fun y : Parameters d M × Mat (ZMod d) => y.1.2.2.1) (by intros; fun_prop) bs hbs R
  have hV := smooth_encode hE (P:=fun y : Parameters d M × Mat (ZMod d) => y.1.2.2.2) (by intros; fun_prop) bs hbs (fun _ => 1)
  let u := fun y : Parameters d M × Mat (ZMod d) => nativeScore es t δ w.1 (Q y) (K y) y.2 1
  have hu := smooth_score (Q:=Q) (K:=K) hQ hK (L:=fun y : Parameters d M × Mat (ZMod d) => y.2)
    (by intros; fun_prop) es hes t δ w.1
  let v := fun y : Parameters d M × Mat (ZMod d) => Sum.elim (attended ν t w.1 (u y) (V y)) (Pi.single w.1 ρ)
  have hv (k) : ContDiffAt ℝ ω (fun y : Parameters d M × Mat (ZMod d) => v y k) z := by
    rcases k with i|p
    · exact smooth_attend (u:=u) (V:=V) hu hV ν t w.1 i
    · exact contDiffAt_const
  let r := fun y : Parameters d M × Mat (ZMod d) => unitGain f (unitGain e (E y *ᵥ v y))
  have a := smooth_multiply hE (u:=v) hv
  have b := smooth_normal (u:=fun y => E y *ᵥ v y) a e he
  have c := smooth_normal (u:=fun y => unitGain e (E y *ᵥ v y)) b f hf
  have g := smooth_multiply (A:=fun y => (E y)ᵀ) (fun i j => hE j i) (u:=r) c
  have p (i) : ContDiffAt ℝ ω (fun y : Parameters d M × Mat (ZMod d) => scatter ((E y)ᵀ *ᵥ r y) i) z := by
    rcases i with (_|i)|i
    · exact contDiffAt_const
    · exact g (.inl i)
    · exact g (.inr i)
  exact (smooth_mean (u:=fun y => scatter ((E y)ᵀ *ᵥ r y)) p w.2).analyticAt

theorem at_direction (bs es : List ℝ) (t : Bool) (δ e f ρ : ℝ) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (w : Observed d)
    (p : Parameters d M) (L : Mat (ZMod d)) (s : ℝ) :
    responseFamily M bs es t δ e f ρ ν R w (p,s • L) =
      decoder p.1 bs es t δ e f ρ ν R p.2.1 p.2.2.1 p.2.2.2 w.1 L s w.2 := by
  have g (Q K : Symbol d → ZMod d → ℝ) :
      nativeScore es t δ w.1 Q K (s • L) 1 = nativeScore es t δ w.1 Q K L s := by
    funext i
    unfold nativeScore scores
    simp only [one_smul]
    rfl
  simp only [responseFamily,decoder,g]

theorem generic_native (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1) :
    let A := responseFamily M bs es t δ e f ρ ν R
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by
  intro A
  obtain ⟨E,_,_,Q,K,V,h⟩ := native_witness hd hm bs es hbs hne hes t δ e f ρ he hf ν R hr
  let p : Parameters d M := (E,Q,K,V)
  have ha : ∀ j θ, AnalyticAt ℝ (A j) (θ,0) :=
    fun j θ => analytic_family M bs es hbs hes t δ e f ρ he hf ν R j (θ,0)
  apply generic_jac A ha p
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro L hz
  apply Subtype.ext
  apply (h L.val L.property).2
  intro j i
  have g := (line_derivative A ha p L (j,i)).deriv
  rw [hz] at g
  simp only [A,at_direction,p,Pi.zero_apply] at g
  exact g

end PLDR.Metric.Readout
