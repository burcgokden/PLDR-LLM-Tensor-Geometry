module
public import SliceCore.Fourth.Table
@[expose] public section
namespace IntegralSlices.Circuit
open Four

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem rows0 : ∀ b c d : I, checkRow 0 0 b c d = true := by decide +kernel

theorem rows1 : ∀ b c d : I, checkRow 0 1 b c d = true := by decide +kernel

theorem rows2 : ∀ b c d : I, checkRow 0 2 b c d = true := by decide +kernel

theorem rows3 : ∀ b c d : I, checkRow 0 3 b c d = true := by decide +kernel

theorem rows4 : ∀ b c d : I, checkRow 1 0 b c d = true := by decide +kernel

theorem rows5 : ∀ b c d : I, checkRow 1 1 b c d = true := by decide +kernel

theorem rows6 : ∀ b c d : I, checkRow 1 2 b c d = true := by decide +kernel

theorem rows7 : ∀ b c d : I, checkRow 1 3 b c d = true := by decide +kernel

theorem rows8 : ∀ b c d : I, checkRow 2 0 b c d = true := by decide +kernel

theorem rows9 : ∀ b c d : I, checkRow 2 1 b c d = true := by decide +kernel

theorem rows10 : ∀ b c d : I, checkRow 2 2 b c d = true := by decide +kernel

theorem rows11 : ∀ b c d : I, checkRow 2 3 b c d = true := by decide +kernel

theorem rows12 : ∀ b c d : I, checkRow 3 0 b c d = true := by decide +kernel

theorem rows13 : ∀ b c d : I, checkRow 3 1 b c d = true := by decide +kernel

theorem rows14 : ∀ b c d : I, checkRow 3 2 b c d = true := by decide +kernel

theorem rows15 : ∀ b c d : I, checkRow 3 3 b c d = true := by decide +kernel

theorem all_rows (a u b c d : I) : checkRow a u b c d = true := by
  fin_cases a <;> fin_cases u
  · exact rows0 b c d
  · exact rows1 b c d
  · exact rows2 b c d
  · exact rows3 b c d
  · exact rows4 b c d
  · exact rows5 b c d
  · exact rows6 b c d
  · exact rows7 b c d
  · exact rows8 b c d
  · exact rows9 b c d
  · exact rows10 b c d
  · exact rows11 b c d
  · exact rows12 b c d
  · exact rows13 b c d
  · exact rows14 b c d
  · exact rows15 b c d

theorem integer_four : Realizes 2 true 4 10 := by
  apply four_of_certificate d1 d2 d3 (fun _ _ => trit_le _ _) (fun _ _ => trit_le _ _)
    (fun _ _ => trit_le _ _) inverse
  rintro u ⟨⟨a,b⟩,c,d⟩
  have h := of_decide_eq_true (all_rows a u b c d)
  rw [← Nat.cast_pow]
  exact h


end IntegralSlices.Circuit
