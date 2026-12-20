module

public import SliceCore.Growth

/-! The one-step rounding losses telescope. One spare label suffices
uniformly in the number of tensor factors. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
variable {d m N : ℕ} {c : Bool}

theorem count_twice (d : ℕ) (c : Bool) :
    2*count d c + (if c then 2 else 0) = (d+2)*(d+3) := by
  have h : 2 ∣ (d+2)*(d+3) := by
    by_cases e : 2 ∣ d+2
    · exact dvd_mul_of_dvd_left e _
    · exact dvd_mul_of_dvd_right (by omega) _
  have : 6 ≤ (d+2)*(d+3) := by nlinarith
  unfold count
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem width_le_count (d : ℕ) (c : Bool) : d+2 ≤ count d c := by
  have h := count_twice d c
  split at h <;> nlinarith

theorem partial_bound (hd : 1 ≤ d) (hw : m < d+2) :
    m*count d true + (d+2) ≤ partialRows d m*(d+2) + count d true := by
  have a := width_le_count d true
  have b : 2*count d true + 2 = (d+2)*(d+3) := count_twice d true
  unfold partialRows
  split
  · interval_cases m <;> simp [a,add_comm]
  · split
    · have u : m*(d+3) ≤ 2*(m*(d+3)/2-2)+5 := by omega
      have h : 4 ≤ d := by omega
      nlinarith [Nat.mul_le_mul_right (d+2) u,congrArg (m * ·) b,
        Nat.mul_le_mul_right (d+2) h]
    · by_cases e : d = 1
      · have : m = 2 := by omega
        subst d; subst m; decide
      have u : m*(d+3) ≤ 2*(m*(d+3)/2-1)+3 := by omega
      have h : 2 ≤ d := by omega
      nlinarith [Nat.mul_le_mul_right (d+2) u,congrArg (m * ·) b,
        Nat.mul_le_mul_right (d+2) h]

theorem grow_bound (hd : 1 ≤ d) (c : Bool) (m : ℕ) :
    m*count d c + (d+2) ≤ grow d c m*(d+2) + count d c := by
  cases c
  · have b : 2*count d false = (d+2)*(d+3) := by simpa using count_twice d false
    have u : m*(d+3) ≤ 2*(m*(d+3)/2)+1 := by omega
    change _ ≤ m*(d+3)/2*(d+2)+count d false
    nlinarith [Nat.mul_le_mul_right (d+2) u,congrArg (m * ·) b]
  · have e := partial_bound hd (Nat.mod_lt m (by omega))
    have h := congrArg (· * count d true) (Nat.div_add_mod' m (d+2))
    simp only [grow,ite_true]
    nlinarith

theorem grow_ge (hd : 1 ≤ d) (c : Bool) (m : ℕ) (hm : 2 ≤ m) : 2 ≤ grow d c m := by
  have h := grow_bound hd c m
  by_contra! e
  nlinarith [width_le_count d c]

theorem iter_bound (hd : 1 ≤ d) (c : Bool) (n m : ℕ) :
    m*count d c ^ n + (d+2)^n ≤ ((grow d c)^[n] m)*(d+2)^n + count d c ^ n := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,pow_succ',pow_succ']
    nlinarith only [Nat.mul_le_mul_right (count d c ^ n) (grow_bound hd c m),
      Nat.mul_le_mul_right (d+2) (ih (grow d c m))]

theorem grown (hd : 1 ≤ d) (hm : 2 ≤ m) (h : (d+2)^N ≤ (grow d c)^[N] m) :
    Realizes d c N m :=
  (iterate_rect (block d c) (grow d c) (grow_ge hd c) (grows d c hd) N m hm).realize h

theorem within_one (hd : 1 ≤ d) (c : Bool) (N : ℕ) :
    Realizes d c N (ceiling d c N + 1) := by
  have h := (ceiling_le d N (ceiling d c N) c).mp le_rfl
  have hp : 0 < (d+2)^N := by positivity
  have hm : 2 ≤ ceiling d c N + 1 := by
    by_contra! e
    rw [show ceiling d c N = 0 by omega,zero_mul] at h
    exact (Nat.not_le_of_lt (Nat.mul_pos hp hp)) h
  apply grown hd hm
  apply (Nat.mul_le_mul_right_iff hp).mp
  have b := iter_bound hd c N (ceiling d c N+1)
  rw [Nat.add_mul,one_mul] at b
  omega

end IntegralSlices
