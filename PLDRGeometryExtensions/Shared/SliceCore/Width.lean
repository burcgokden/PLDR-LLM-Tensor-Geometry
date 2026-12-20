module

public import SliceCore.Gap

/-! A numerical corollary. The only computations are on label counts.
The rectangular maps and their surjectivity are already proved in general. -/
@[expose] public section
noncomputable section
namespace IntegralSlices

/-- Splitting off a triple can avoid a single leftover label. -/
def boost (d : ℕ) (c : Bool) (m : ℕ) : ℕ :=
  if 5 ≤ m then max (grow d c m) (grow d c (m-3) + grow d c 3) else grow d c m

theorem boost_ge {d : ℕ} (hd : 1 ≤ d) (c : Bool) (m : ℕ) (hm : 2 ≤ m) :
    2 ≤ boost d c m := by
  have := grow_ge hd c m hm
  unfold boost
  split <;> omega

theorem boosted {d : ℕ} (hd : 1 ≤ d) (c : Bool) (m : ℕ) (hm : 2 ≤ m) :
    Rect (block d c) m (boost d c m) := by
  have a := grows d c hd m hm
  unfold boost
  split
  · have b := (grows d c hd (m-3) (by omega)).add (grows d c hd 3 (by decide))
    rw [Nat.sub_add_cancel (by omega)] at b
    rcases le_total (grow d c m) (grow d c (m-3)+grow d c 3) with h|h
    · rw [max_eq_right h]; exact b
    · rw [max_eq_left h]; exact a
  · exact a

def fits (d N : ℕ) (c : Bool) : Prop :=
  2 ≤ ceiling d c N ∧ (d+2)^N ≤ (boost d c)^[N] (ceiling d c N)

instance (d N : ℕ) (c : Bool) : Decidable (fits d N c) := by
  unfold fits
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem fits64 (N : ℕ) (c : Bool) (hn : 1 ≤ N) (hk : N ≤ 79) :
    fits 62 N c := by
  interval_cases N <;> cases c <;> decide +kernel

theorem exact_of_fits {d N m : ℕ} {c : Bool} (hd : 1 ≤ d) (hf : fits d N c) :
    Realizes d c N m ↔ ceiling d c N ≤ m := by
  refine ⟨necessary, fun h => ?_⟩
  have t := iterate_rect (block d c) (boost d c) (boost_ge hd c) (boosted hd c) N _ hf.1
  exact (t.pad h).realize hf.2

end IntegralSlices
