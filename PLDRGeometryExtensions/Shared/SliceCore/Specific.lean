module

public import SliceCore.Advance
public import SliceCore.Six
public import SliceCore.Four
public import SliceCore.Width

/-! Exact threshold statements from the additional kernel constructions. -/
@[expose] public section
noncomputable section
namespace IntegralSlices

theorem Realizes.pad {d N m k : ℕ} {c : Bool} (h : Realizes d c N m) (hm : m ≤ k) :
    Realizes d c N k := by
  have t : Rect (words (block d c) N) m ((d+2)^N) :=
    Covers.rect h (by simp) (by simp [Index])
  exact (t.pad hm).realize le_rfl

theorem Realizes.threshold {d N : ℕ} {c : Bool}
    (h : Realizes d c N (ceiling d c N)) (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (m : ℕ) :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) :=
  ⟨⟨site_lower,fun hm => (h.pad hm).sites T⟩,rings_iff.trans ⟨necessary,h.pad⟩⟩

theorem centered_small (N : ℕ) (hn : 1 ≤ N) (hk : N ≤ 11) :
    Realizes 1 true N (ceiling 1 true N) := by
  by_cases h : N = 3
  · subst N; exact Three.three
  by_cases h' : N = 5
  · subst N; exact Three.five
  exact Three.through_eleven N hn hk

theorem ordinary_six (N : ℕ) (hn : 1 ≤ N) (hk : N ≤ 41) :
    Realizes 4 false N (ceiling 4 false N) := by
  by_cases h : N = 2
  · subst N; exact Six.square
  apply (exact_of_fits (by decide : 1 ≤ 4) _).mpr le_rfl
  interval_cases N <;> first | decide +kernel | contradiction

theorem centered_four (N : ℕ) (hn : N = 3 ∨ N = 5) :
    Realizes 2 true N (ceiling 2 true N) := by
  rcases hn with rfl|rfl
  · exact Four.three
  · exact Four.five

end IntegralSlices
