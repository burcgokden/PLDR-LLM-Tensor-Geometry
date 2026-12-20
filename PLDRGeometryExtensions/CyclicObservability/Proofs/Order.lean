module
public import Proofs.Planes
public import Proofs.Distinct
public import Proofs.Repeated

/-! Chronological positions for the distinct and repeated panels. The
last zero in the smallest anchor schedule is the endpoint of the call.
The padding rotations still start at time zero. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Network
open Matrix Wires Readout Visible Finset Reuse

variable {q d : ℕ} [NeZero q] [NeZero d] {I C O T : Type}
  [Fintype I] [DecidableEq I]

def OrderedCall (r : Panel I O C T) (R : ℕ → Mat I) (j : C) (a : ℕ) : Prop :=
  ∃ pos : ℕ → T, (∀ k < a, r.rot j (pos k) = R k) ∧
    r.rot j (r.endpoint j) = R a ∧
    ∀ f : T → ℝ, r.total j f = (∑ k ∈ range a, f (pos k)) + f (r.endpoint j)

def prior (q n : ℕ) [NeZero q] (b k : ℕ) : Slot (ZMod q) :=
  if k < n then .inl (k + (if b = q then 1 else 0))
  else if k < n+q then .inr ((k-n:ℕ),false)
  else .inr ((k-(n+q):ℕ),true)

theorem repeat_rot (n : ℕ) (t : Bool) (ord : C → ℕ) (hl : ∀ j, ord j ≤ q)
    (R : ℕ → Mat I) (hr : rotations q R) (j : C) (k : ℕ) (hk : k < endPos q n t (ord j)) :
    (repeatPanel (schedule q n t ord R)).rot j (prior q n (ord j) k) = R k := by
  have h := hl j
  unfold prior
  split
  · by_cases e : ord j = q <;> simp [repeatPanel,schedule,e]
  split
  · have h' : k-n < q := by omega
    simp [repeatPanel,schedule,ZMod.val_natCast,Nat.mod_eq_of_lt h']
    congr 1
    omega
  have ht : t = true := by cases t <;> simp [endPos] at hk ⊢; omega
  subst t
  simp [endPos] at hk
  let i := ((k-(n+q):ℕ) : ZMod q)
  have e : i.val = k-(n+q) := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hrep : (schedule q n true ord R).repeated j i = true := by
    simp [schedule,repeats,e]
    omega
  change ((schedule q n true ord R).relative j)ᵀ * (schedule q n true ord R).firstRot i = _
  rw [at_repeat n true ord R hr.2.1 j i hrep,endPos,e]
  congr 1
  simp
  omega

theorem letters_sum (f : ZMod q → ℝ) : ∑ i, f i = ∑ j ∈ range q, f j := by
  apply sum_bij (fun i _ => i.val)
  · exact fun i _ => mem_range.mpr i.val_lt
  · exact fun _ _ _ _ e => ZMod.val_injective q e
  · intro i h
    exact ⟨i,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp h)]⟩
  · intro i _
    rw [ZMod.natCast_zmod_val]

theorem prefix_sum (f : ZMod q → ℝ) (b : ℕ) (h : b ≤ q) :
    (∑ i, if i.val < b then f i else 0) = ∑ i ∈ range b, f i := by
  rw [← sum_filter]
  apply sum_bij (fun i _ => i.val)
  · exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ e => ZMod.val_injective q e
  · intro i hi
    have hi' := mem_range.mp hi
    have e : (i : ZMod q).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,e.trans_lt hi'⟩,e⟩
  · intro i _
    rw [ZMod.natCast_zmod_val]

theorem probe_sum (f : ZMod q → ℝ) (b : ℕ) (h : b ≤ q) (t : Bool) :
    (∑ i, if repeats t b i.val then f i else 0) =
      (∑ i ∈ range (if t then b else 0), f i) + (if b < q then f b else 0) := by
  have one : (∑ i, if i.val = b then f i else 0) = if b < q then f b else 0 := by
    by_cases hb : b < q
    · have e (i : ZMod q) : i.val = b ↔ i = b := by
        constructor
        · rintro rfl
          exact (ZMod.natCast_zmod_val i).symm
        · rintro rfl
          rw [ZMod.val_natCast,Nat.mod_eq_of_lt hb]
      simp [e,hb]
    rw [ite_eq_right hb]
    exact sum_eq_zero fun i _ => ite_eq_right (by have := i.val_lt; omega)
  cases t
  · simpa [repeats] using one
  have e (i : ZMod q) : (if repeats true b i.val then f i else 0) =
      (if i.val < b then f i else 0) + (if i.val = b then f i else 0) := by
    simp only [repeats,ite_true,decide_eq_true_eq]
    split_ifs <;> first | omega | simp
  simp only [e,sum_add_distrib,prefix_sum f b h,one,ite_true]

theorem before_sum (n b : ℕ) (t : Bool) (f : Slot (ZMod q) → ℝ) :
    (∑ k ∈ range (endPos q n t b), f (prior q n b k)) =
      (∑ k ∈ range n, f (.inl (k + if b=q then 1 else 0))) +
      (∑ i : ZMod q, f (.inr (i,false))) +
      (∑ i ∈ range (if t then b else 0), f (.inr (i,true))) := by
  rw [endPos,sum_range_add,sum_range_add,letters_sum (fun i : ZMod q => f (.inr (i,false)))]
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro k hk
      simp [prior,mem_range.mp hk]
    apply sum_congr rfl
    intro k hk
    have hx := mem_range.mp hk
    simp [prior,hx]
  apply sum_congr rfl
  intro k _
  have e : ¬ n+q+k < n := by omega
  simp [prior,e]

theorem repeated_order (n : ℕ) (t : Bool) (ord : C → ℕ) (hl : ∀ j, ord j ≤ q)
    (R : ℕ → Mat I) (hr : rotations q R) (j : C) :
    OrderedCall (repeatPanel (schedule q n t ord R)) R j (endPos q n t (ord j)) := by
  refine ⟨prior q n (ord j),repeat_rot n t ord hl R hr j,?_,?_⟩
  · have h := endpoint_time n t ord hl R hr j
    simp only [lastRot] at h
    simp only [repeatPanel]
    cases e : (schedule q n t ord R).endpoint j <;> simpa [e] using h
  intro f
  rw [before_sum]
  simp only [repeatPanel,schedule,sum_add_distrib]
  erw [probe_sum (fun i : ZMod q => f (.inr (i,true))) _ (hl j) t]
  by_cases he : ord j = q
  · simp [he,probeAt,sum_range_succ']
    ring
  have hj : ord j < q := lt_of_le_of_ne (hl _) he
  simp [he,hj,probeAt]
  ring

def sequenceAt (d ν : ℕ) [NeZero d] (k : ℕ) : Position d :=
  if k < ν then .inl k else if k < ν+d then .inr (.inl ((k-ν:ℕ):ZMod d))
  else .inr (.inr ⟨(k-(ν+d))%(d/2+1),Nat.mod_lt _ (by omega)⟩)

def forSymbol (ν : ℕ) (t : Bool) (R : ℕ → Mat (ZMod d)) : Symbol d → Mat (ZMod d) :=
  Sum.elim (fun i => R (ν+i.val)) (fun j => R (endPos d ν t j.val))

omit [NeZero d] in
theorem probe_prefix (t : Bool) (j : Probe d) (f : Probe d → ℝ) :
    (∑ i ∈ included t j, f i) =
      (∑ k ∈ range (if t then j.val else 0), f ⟨k%(d/2+1),Nat.mod_lt _ (by omega)⟩) + f j := by
  cases t
  · simp [included]
  simp only [ite_true,included]
  have h : Iic j = insert j (Iio j) := by ext i; simp [le_iff_eq_or_lt]
  rw [h,sum_insert (by simp),add_comm]
  congr 1
  apply sum_bij (fun i _ => i.val)
  · exact fun i hi => mem_range.mpr (show i < j from mem_Iio.mp hi)
  · exact fun _ _ _ _ e => Fin.ext e
  · intro k hk
    have he := mem_range.mp hk
    exact ⟨⟨k,he.trans j.isLt⟩,mem_Iio.mpr he,rfl⟩
  intro i _
  simp [Nat.mod_eq_of_lt i.isLt]

theorem distinct_order (p : Floors) (ι : Alphabet d ↪ O) (ν : ℕ)
    (R : ℕ → Mat (ZMod d)) (j : Probe d) :
    OrderedCall (distinct p ι ν (forSymbol ν p.tied R) R) R j (endPos d ν p.tied j.val) := by
  refine ⟨sequenceAt d ν,?_,rfl,?_⟩
  · intro k hk
    unfold sequenceAt
    split
    · rfl
    split
    · have h' : k-ν < d := by omega
      simp [distinct,forSymbol,ZMod.val_natCast,Nat.mod_eq_of_lt h']
      congr 1; omega
    have ht : p.tied = true := by
      by_contra! h
      simp [endPos,h] at hk
      omega
    simp [endPos,ht] at hk
    have e : k-(ν+d) < d/2+1 := by have := j.isLt; omega
    simp [distinct,forSymbol,endPos,ht,Nat.mod_eq_of_lt e]
    congr 1
    omega
  intro f
  simp only [distinct]
  erw [probe_prefix p.tied j (fun i => f (.inr (.inr i))),endPos,sum_range_add,sum_range_add,
    letters_sum (fun i : ZMod d => f (.inr (.inl i))),← add_assoc]
  congr 1
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro k hk
      simp [sequenceAt,mem_range.mp hk]
    apply sum_congr rfl
    intro k hk
    simp [sequenceAt,mem_range.mp hk]
  apply sum_congr rfl
  intro k _
  simp [sequenceAt,show ¬ ν+d+k < ν by omega]

omit [NeZero d] in
theorem from_order {M : ℕ} {H Θ : Type} [Fintype H] [Fintype C]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (p : Floors) (hp : p.valid) (r : Panel I O C T)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (hw : free p W) (h : Regular W F)
    (a : C → ℕ) (order : ∀ j, OrderedCall r (Rotary.planes e freq) j (a j)) :
    ∃ pos : C → ℕ → T, (∀ j, (∀ k < a j, r.rot j (pos j k) = Rotary.planes e freq k) ∧
       (∀ f, r.total j f = (∑ k ∈ range (a j), f (pos j k)) + f (r.endpoint j))) ∧
      let Q (θ : Θ) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
        Matrix.of fun i k => query p (W θ) (F θ) r j (pos j i.val) (e.symm k)
      ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, ∀ j, (Q θ j).rank = min (a j) d ∧
        ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by
  choose pos hpos using order
  refine ⟨pos,fun j => ⟨(hpos j).1,(hpos j).2.2⟩,?_⟩
  exact all_network_frames e freq hd p hp r W F hw h a
    (fun j k => pos j k.val) (fun j k => (hpos j).1 _ k.isLt)

end PLDR.Metric.Network
