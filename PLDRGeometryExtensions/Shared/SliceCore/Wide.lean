module

public import SliceCore.Specific

/-! Uniform exact regions from a comparison of powers. -/
@[expose] public section
noncomputable section
namespace IntegralSlices

private theorem gap_power (w n : ℕ) :
    (w+1)^(n+1) ≤ w^(n+1)+(n+1)*(w+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw := Nat.pow_le_pow_left (Nat.le_succ w) (n+1)
    calc
      _ = (w+1)^(n+1)*(w+1) := pow_succ _ _
      _ ≤ (w^(n+1)+(n+1)*(w+1)^n)*(w+1) := Nat.mul_le_mul_right _ ih
      _ = w^(n+1+1)+w^(n+1)+(n+1)*(w+1)^(n+1) := by ring
      _ ≤ _ := by nlinarith

theorem wide (d N : ℕ) (c : Bool) (hw : N*2^N ≤ d+2) :
    ceiling d c N = 2^N := by
  refine le_antisymm (necessary (repeated_cover d N c)) ?_
  cases N with
  | zero => simp [ceiling]
  | succ n =>
    by_contra! h
    have a := (ceiling_le d (n+1) (2^(n+1)-1) c).mp (by omega)
    let k := 2^(n+1)
    have hk : 0 < k := by unfold k; positivity
    have u : k * count d c ^ (n+1) ≤ (d+2)^(n+1) * (d+3)^(n+1) := by
      unfold k
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by have := count_twice d c; omega) _
    have b : k * (d+2)^(n+1) ≤ (k-1) * (d+3)^(n+1) := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (d+2)^(n+1))
      calc
        _ = k * ((d+2)^(n+1)*(d+2)^(n+1)) := by ring
        _ ≤ k * ((k-1) * count d c ^ (n+1)) := Nat.mul_le_mul_left _ a
        _ = (k-1)*(k * count d c ^ (n+1)) := by ring
        _ ≤ (k-1)*((d+2)^(n+1) * (d+3)^(n+1)) := Nat.mul_le_mul_left _ u
        _ = _ := by ring
    have e : k * (n+1) * (d+3)^n < (d+3)^(n+1) := by
      rw [pow_succ, Nat.mul_comm ((d+3)^n)]
      exact Nat.mul_lt_mul_of_pos_right (by unfold k; rw [mul_comm]; omega) (by positivity)
    have g := Nat.mul_le_mul_left k (gap_power (d+2) n)
    rw [Nat.mul_add, ← Nat.mul_assoc] at g
    have r : k * (d+3)^(n+1) = (k-1)*(d+3)^(n+1)+(d+3)^(n+1) := by
      rw [← Nat.succ_mul, show (k-1).succ = k by omega]
    rw [show d+2+1 = d+3 by rfl] at g
    omega

theorem wide_exact {d N : ℕ} (c : Bool) (h : N*2^N ≤ d+2) :
    Realizes d c N (ceiling d c N) := by
  rw [wide d N c h]
  exact repeated_cover d N c

theorem square_exact {d : ℕ} (hd : 1 ≤ d) (c : Bool) :
    Realizes d c 2 (ceiling d c 2) := by
  by_cases hw : 2*2^2 ≤ d+2
  · exact wide_exact c hw
  have : d ≤ 5 := by omega
  interval_cases d <;> cases c <;>
    first | exact Six.square | exact (exact_of_fits hd (by decide +kernel)).mpr le_rfl

theorem first_two {d N : ℕ} (hd : 1 ≤ d) (hn : N ≤ 2) (c : Bool) :
    Realizes d c N (ceiling d c N) := by
  interval_cases N
  · exact wide_exact c (by simp)
  · exact wide_exact c (by simp)
  · exact square_exact hd c

end IntegralSlices
