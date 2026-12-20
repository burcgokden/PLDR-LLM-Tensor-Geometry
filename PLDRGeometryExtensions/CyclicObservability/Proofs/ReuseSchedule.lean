module

public import Proofs.ReuseGeneric

/-! Zero-based positions. Start with n zeros and q positive symbols.
Probe b repeats positive symbol b when b < q. Only the final probe
in the q = 2 anchor panel can have b = q, in which case it is zero.
The tied case uses prefixes. The untied case appends a single probe. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Visible Narrow
open scoped Matrix.Norms.Elementwise

variable {q d : ℕ} [NeZero q] [NeZero d] {C I : Type}
  [Fintype I] [DecidableEq I]

def probeAt (q : ℕ) [NeZero q] (b : ℕ) : Option (ZMod q) :=
  if b < q then some (b : ZMod q) else none

theorem unique_probe (ord : C → ℕ) (hi : Function.Injective ord) (hl : ∀ j, ord j ≤ q) :
    Function.Injective (fun j => probeAt q (ord j)) := by
  intro i j e
  apply hi
  have a := hl i
  have b := hl j
  simp only [probeAt] at e
  split_ifs at e with h k k
  · have eq := congrArg ZMod.val (Option.some.inj e)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] using eq
  · omega

def gap (q : ℕ) (t : Bool) (b : ℕ) := if t then q else q-b

def repeats (t : Bool) (b i : ℕ) := if t then decide (i ≤ b) else decide (i=b)

def endPos (q n : ℕ) (t : Bool) (b : ℕ) := n+q+(if t then b else 0)

def schedule (q n : ℕ) [NeZero q] (t : Bool) (ord : C → ℕ)
    (R : ℕ → Mat I) :
    Layout I (ZMod q) C where
  endpoint j := probeAt q (ord j)
  firstRot i := R (n+i.val)
  relative j := (R (gap q t (min (ord j) (q-1))))ᵀ
  repeated j i := repeats t (ord j) i.val
  padding j := n + (if ord j=q then 1 else 0)
  zeroRot j k := if ord j=q then
      if k=0 then R (endPos q n t (ord j)) else R (k-1)
    else R k

def rotations (q : ℕ) (R : ℕ → Mat I) : Prop :=
  (∀ b, R b * (R b)ᵀ = 1) ∧ (∀ b k, R (b+k) = R k * R b) ∧
  ∀ k, 1 ≤ k → k ≤ q → ∀ z : I → ℝ, (R k)ᵀ *ᵥ z = -z → z = 0

omit [DecidableEq I] in
theorem at_repeat (n : ℕ) (t : Bool) (ord : C → ℕ)
    (R : ℕ → Mat I)
    (hr : ∀ b k, R (b+k) = R k * R b) (j : C) (i : ZMod q)
    (h : (schedule q n t ord R).repeated j i = true) :
    ((schedule q n t ord R).relative j)ᵀ * (schedule q n t ord R).firstRot i =
      R (endPos q n t i.val) := by
  simp only [schedule,transpose_transpose,← hr]
  congr 1
  cases t <;> simp [schedule,repeats,gap,endPos] at h ⊢ <;> have := i.val_lt <;> omega

theorem schedule_valid (n : ℕ) (hn : 0 < n) (t : Bool) (ord : C → ℕ)
    (hi : Function.Injective ord) (hl : ∀ j, ord j ≤ q) (R : ℕ → Mat I)
    (hr : rotations q R) : (schedule q n t ord R).valid := by
  refine ⟨fun _ => hr.1 _,fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_,?_,unique_probe ord hi hl⟩
  · simp only [schedule,transpose_transpose,hr.1]
  · apply hr.2.2
    all_goals have := NeZero.pos q
    all_goals unfold gap; split <;> omega
  · simp only [schedule]; omega
  · simp only [schedule]; split_ifs <;> exact hr.1 _
  · intro j i e
    change probeAt q (ord j) = some i at e
    unfold probeAt at e
    split at e
    · rename_i h
      have eq := Option.some.inj e
      subst i
      cases t <;> simp [schedule,repeats,ZMod.val_natCast,Nat.mod_eq_of_lt h]
    · contradiction

theorem endpoint_time (n : ℕ) (t : Bool) (ord : C → ℕ)
    (hl : ∀ j, ord j ≤ q) (R : ℕ → Mat I)
    (hr : rotations q R) (j : C) :
    lastRot (schedule q n t ord R) j = R (endPos q n t (ord j)) := by
  have a := hl j
  by_cases h : ord j < q
  · simp [lastRot,schedule,probeAt,h,ZMod.val_natCast,Nat.mod_eq_of_lt h,← hr.2.1]
    congr 1
    cases t <;> simp [gap,endPos] <;> omega
  · have e : ord j = q := by omega
    simp [lastRot,schedule,probeAt,e]

def anchorOrder : Option (Fin (q/2+1)) → ℕ
  | none => 0
  | some j => j.val+1

omit [NeZero q] in
theorem anchor_inj : Function.Injective (anchorOrder (q:=q)) := by
  rintro (_|a) (_|b) h <;> simp [anchorOrder] at h ⊢
  exact Fin.ext h

def cyclicLayout (d ν : ℕ) [NeZero d] (_hd : 3 ≤ d) (t : Bool) (R : ℕ → Mat (ZMod d)) :=
  schedule d ν t (fun i : Probe d => i.val) R

def anchorLayout (q ν : ℕ) [NeZero q] (_hq : 2 ≤ q) (t : Bool) (R : ℕ → Mat (Feature q)) :=
  schedule q (ν+1) t (anchorOrder (q:=q)) R

theorem cyclic_schedule {M ν : ℕ} (hd : 3 ≤ d) (hm : 1+d ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (ZMod d)) (hr : rotations d R) (p : Floors) (hp : p.valid) :
    let r := cyclicLayout d ν hd p.tied R
    IsOpen (full r p M pickMask) ∧ Dense (full r p M pickMask) :=
  repeated_cyclic p hd hm _ (schedule_valid _ (by omega) _ _ Fin.val_injective (by intro i; have := i.isLt; omega) _ hr) hp

theorem anchor_schedule {M ν : ℕ} (hq : 2 ≤ q) (hm : 1+q ≤ M) (hn : 2 ≤ ν)
    (R : ℕ → Mat (Feature q)) (hr : rotations q R) (p : Floors) (hp : p.valid) :
    let r := anchorLayout q ν hq p.tied R
    IsOpen (full r p M narrowMask) ∧ Dense (full r p M narrowMask) :=
  repeated_anchor p hq hm _ (schedule_valid _ (by omega) _ _ anchor_inj (by rintro (_|j) <;> simp [anchorOrder]; omega) _ hr) hp

end PLDR.Metric.Reuse
