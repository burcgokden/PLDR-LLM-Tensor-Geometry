module

public import RealCore.ScalarExtension

/-! Finite minima for the unrestricted real site problem. -/
@[expose] public section
noncomputable section
namespace PLDR.Wires.ScalarExtension
open Matrix Slices
open scoped Kronecker
open IntegralSlices (ceiling count)

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    {d N m : ℕ} {c : Bool}

theorem ceil_real (d N : ℕ) (c : Bool) :
    ceiling d c N = ⌈(((d+2 : ℕ) : ℝ)^2 / (count d c : ℝ))^N⌉₊ := by
  have hp : 0 < (count d c : ℝ) := by exact_mod_cast IntegralSlices.positive d c
  suffices a : ∀ k : ℕ, ceiling d c N ≤ k ↔
      ⌈(((d+2 : ℕ) : ℝ)^2 / (count d c : ℝ))^N⌉₊ ≤ k from
    le_antisymm ((a _).mpr le_rfl) ((a _).mp le_rfl)
  intro k
  rw [IntegralSlices.ceiling_le,Nat.ceil_le,div_pow,div_le_iff₀ (by positivity),pow_two,mul_pow]
  norm_cast

def source (K : Type) [Fintype K] [DecidableEq K] (c : Bool) (N : ℕ) :=
  power (blockSlices (polar (if c then centering (Option K) else 1))) N

theorem upper (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.SiteRecovery S d c N m) :
    possible S (source K c N) m :=
  transfer (Fintype.equivOfCardEq (by rw [hw,Fintype.card_fin])) h

theorem lower [Nonempty S] (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : possible S (source K c N) m) : ceiling d c N ≤ m := by
  obtain ⟨F,G,L,h⟩ := h
  have h3 : 3 ≤ Fintype.card (Option K) := by omega
  have a := sharp_cut h3 c N (F ⊗ₖ G) L h
  rw [IntegralSlices.ceiling_le]
  have t : (d+2+1).choose 2 = (d+2)*(d+3)/2 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm]
  simpa only [hw,t,pow_two,Fintype.card_fin,count] using a

theorem bounds [Nonempty S] (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.SiteRecovery S d c N m) :
    ceiling d c N ≤ minimumLabels S (source K c N) ∧
      minimumLabels S (source K c N) ≤ m := by
  have a := upper hw h
  exact ⟨lower hd hw (Nat.sInf_mem (s := {k | possible S (source K c N) k}) ⟨m,a⟩),
    Nat.sInf_le (s := {k | possible S (source K c N) k}) a⟩

theorem exact_min (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : IntegralSlices.exactRange d c N) (m : ℕ) :
    minimumLabels S (source K c N) = ceiling d c N ∧
    (possible S (source K c N) m ↔ ceiling d c N ≤ m) := by
  have r := IntegralSlices.covered_exact hd h
  have a := bounds hd hw (r.sites S)
  exact ⟨le_antisymm a.2 a.1, lower hd hw, fun e => upper hw ((r.pad e).sites S)⟩

theorem one (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) (c : Bool) :
    minimumLabels S (source K c 1) = 2 := by
  rw [(exact_min S hd hw (c := c) (N := 1) (Or.inl (by decide)) 0).1,
    IntegralSlices.wide _ _ c (by simp), pow_one]

end PLDR.Wires.ScalarExtension
