module
public import RealCore.Fourth
public import RealCore.Square.Budget

/-! Exact rational transfer in the square range and the real optimum at every power. -/
@[expose] public section
noncomputable section
namespace PLDR.Wires.ScalarExtension
open IntegralSlices RestrictedImage RationalBlocks CeilingProof

theorem all_powers (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2) :
    minimumLabels S (source K c N) = ceiling d c N ∧
      ∀ m, possible S (source K c N) m ↔ ceiling d c N ≤ m := by
  by_cases small : (d+2 ≤ 64 ∧ N ≤ 256) ∨ N ≤ 11
  · exact all_window S d N c hd hw small
  have hn : 12 ≤ N := by omega
  have ht : 1512 ≤ eta c (d+2:ℕ) ^ N * weight c (d+2:ℕ) ^ 4 := by
    apply square_size (by exact_mod_cast (show 3 ≤ d+2 by omega)) hn
    by_cases h : d+2 ≤ 64
    · right; omega
    left
    exact_mod_cast (show 64 ≤ d+2 by omega)
  obtain ⟨A,Y,e⟩ := RealBounds.square_minor hd hn ht
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (α:=RestrictedImage.Word d N) (β:=Fin ((d+2)^N)) (by simp [RestrictedImage.Word,IntegralSlices.Index])
  have b := (from_minor A Y e).rows a
  have v (m : ℕ) (h : ceiling d c N ≤ m) : possible S (source K c N) m :=
    rational_transfer (Fintype.equivOfCardEq (by rw [hw,Fintype.card_fin])) (b.pad h)
  let E := {m | possible S (source K c N) m}
  have r : ceiling d c N ∈ E := v _ le_rfl
  exact ⟨le_antisymm (Nat.sInf_le r) (lower hd hw (Nat.sInf_mem (s:=E) ⟨_,r⟩)),
    fun m => ⟨lower hd hw, v m⟩⟩

end PLDR.Wires.ScalarExtension
