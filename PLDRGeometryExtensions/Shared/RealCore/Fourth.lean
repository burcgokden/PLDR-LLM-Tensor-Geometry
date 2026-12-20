module
public import RealCore.Binary.Rows
public import RealCore.Binary.Sound
public import SliceCore.Windows

/-! Exact unrestricted recovery at centered width four and power four.
The right inverse over the binary field certifies a nonzero integer minor.
The real minimum then follows by rational transfer and the output cut. -/
@[expose] public section
noncomputable section
namespace PLDR.Wires.ScalarExtension

open Matrix Slices IntegralSlices

theorem fourth (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (hw : Fintype.card (Option K) = 2+2) :
    minimumLabels S (source K true 4) = ceiling 2 true 4 ∧
      ∀ m, possible S (source K true 4) m ↔ ceiling 2 true 4 ≤ m := by
  have a := Binary.rational Binary.data Binary.rows Binary.rows_ok
  rw [show ceiling 2 true 4 = 10 by decide +kernel]
  have v (m : ℕ) (h : 10 ≤ m) : possible S (source K true 4) m :=
    rational_transfer (Fintype.equivOfCardEq (by rw [hw,Fintype.card_fin])) (a.pad h)
  have lo {m} (h : possible S (source K true 4) m) : 10 ≤ m := by
    have h' := lower (by decide : 1 ≤ 2) hw h
    rw [show ceiling 2 true 4 = 10 by decide +kernel] at h'
    exact h'
  let E := {m | possible S (source K true 4) m}
  have r : 10 ∈ E := v _ le_rfl
  exact ⟨le_antisymm (Nat.sInf_le r) (lo (Nat.sInf_mem (s:=E) ⟨_,r⟩)),
    fun m => ⟨lo,v m⟩⟩

theorem all_window (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : (d+2 ≤ 64 ∧ N ≤ 256) ∨ N ≤ 11) :
    minimumLabels S (source K c N) = ceiling d c N ∧
      ∀ m, possible S (source K c N) m ↔ ceiling d c N ≤ m := by
  by_cases a : N = 4 ∧ d+2 = 4 ∧ c = true
  · obtain ⟨rfl,hd4,rfl⟩ := a
    have : d = 2 := by omega
    subst d
    exact fourth S hw
  have r := Incidence.in_window (c:=c) hd h (by
    rintro ⟨rfl,rfl,rfl⟩
    exact a ⟨rfl,rfl,rfl⟩)
  have b := bounds hd hw (r.sites S)
  exact ⟨le_antisymm b.2 b.1,fun _ => ⟨lower hd hw,fun e => upper hw ((r.pad e).sites S)⟩⟩

end PLDR.Wires.ScalarExtension
