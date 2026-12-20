module
public import SliceCore.Four

/-! Signed packed arithmetic for the 1024 independent columns. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Circuit
open Finset
set_option exponentiation.threshold 4096

def radix : ℕ := 2^28
def spanWord (a n : ℕ) : ℕ := ∑ i ∈ range n, a * radix^i

theorem step (a n : ℕ) : spanWord a (n+1) = a + radix * spanWord a n := by
  unfold spanWord
  rw [sum_range_succ',mul_sum,add_comm]
  congr 1
  · simp
  apply sum_congr rfl
  intro i _
  ring

theorem expandWord (a n : ℕ) :
    a + spanWord a n * (radix-1) = a * radix^n := by
  induction n with
  | zero => simp [spanWord]
  | succ n ih =>
    unfold spanWord at *
    rw [sum_range_succ]
    unfold radix at *
    norm_num at *
    rw [pow_succ]
    linarith

def lanes (a : ℕ) := a * ((radix^1024-1) / (radix-1))
theorem lanes_eq (a : ℕ) : lanes a = spanWord a 1024 := by
  have e := expandWord a 1024
  have h : radix^1024 = 1 + (radix^1024-1)/(radix-1)*(radix-1) := by decide +kernel
  apply Nat.eq_of_mul_eq_mul_right (show 0 < radix-1 by decide)
  unfold lanes
  rw [h] at e
  rw [mul_assoc]
  rw [mul_add,mul_one] at e
  exact (Nat.add_left_cancel e).symm

def digit (x i : ℕ) := x / radix^i % radix

theorem digit_word {i n a : ℕ} (hi : i < n) (ha : a < radix) :
    digit (spanWord a n) i = a := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [step]
      simp [digit, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [step]
      unfold digit
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (show 0 < radix by decide),
        Nat.div_eq_of_lt ha,zero_add]
      exact ih (by omega)

def safe (x : ℕ) := x &&& lanes 8191 = x

theorem digit_le {x i : ℕ} (h : safe x) (hi : i < 1024) : digit x i ≤ 8191 := by
  have hm : digit (lanes 8191) i = 8191 := by rw [lanes_eq,digit_word hi (by decide)]
  rw [← hm]
  unfold digit
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (lanes 8191)]
  apply Nat.div_le_div_right
  rw [← pow_succ,radix,← pow_mul,← Nat.and_two_pow_sub_one_eq_mod,← Nat.and_two_pow_sub_one_eq_mod]
  conv_lhs => rw [← show x &&& lanes 8191 = x from h]
  rw [Nat.and_assoc]
  exact Nat.and_le_right

theorem digit_expand (x n : ℕ) :
    x = (∑ i ∈ range n, digit x i * radix^i) + x/radix^n * radix^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    apply ih.trans
    congr 1
    rw [pow_succ,← Nat.div_div_eq_div_mul, mul_comm (radix^n) radix,← mul_assoc,
      ← add_mul,mul_comm (x/radix^n/radix),add_comm, digit, Nat.div_add_mod]

def unpack (x i : ℕ) : ℤ := digit x i - (4096:ℤ)
def signed (x : ℕ) := (x : ℤ) - lanes 4096

theorem unpack_bound {x : ℕ} (h : safe x) (i : ℕ) (hi : i < 1024) :
    |unpack x i| ≤ 4096 := by
  have e := digit_le h hi
  unfold unpack
  rw [abs_le]
  omega

theorem signed_sum {x : ℕ} (h : safe x) :
    signed x = ∑ i ∈ range 1024, unpack x i * (radix:ℤ)^i := by
  have hl : x < radix^1024 := by
    have hh : x ≤ lanes 8191 := (show x &&& lanes 8191 = x from h) ▸ Nat.and_le_right
    exact hh.trans_lt (by decide +kernel)
  have he := digit_expand x 1024
  rw [Nat.div_eq_of_lt hl,zero_mul,add_zero] at he
  unfold signed unpack
  rw [lanes_eq]
  unfold spanWord
  simp only [sub_mul,sum_sub_distrib,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply congrArg₂ (· - ·) _ rfl
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using congrArg (Nat.cast (R:=ℤ)) he

theorem unique {f : ℕ → ℤ} (n : ℕ) (h : ∀ i < n, |f i| < (radix:ℤ))
    (z : ∑ i ∈ range n, f i * (radix:ℤ)^i = 0) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let y := ∑ i ∈ range n, f (i+1) * (radix:ℤ)^i
    have he : y * radix + f 0 = 0 := by
      unfold y
      rw [Finset.sum_mul]
      simpa only [sum_range_succ',pow_succ,pow_zero,mul_one,mul_assoc] using z
    have hf : f 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(radix:ℤ))
      · exact ⟨-y,by linarith⟩
      apply Nat.cast_lt (α:=ℤ) |>.mp
      rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (show 0 ≤ (radix:ℤ) by exact Nat.cast_nonneg _)]
      exact h 0 (by omega)
    have hy : y = 0 := by
      rw [hf,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (by decide)
    rintro (_|i) hi
    · exact hf
    exact ih (f:=fun i => f (i+1)) (fun j hj => h _ (by omega)) hy i (by omega)

def LinearBound (b : ℕ) (F : (ℕ → ℤ) → ℤ) : Prop :=
  (∀ (x : ℕ → ℕ → ℤ) (n : ℕ) (w : ℕ → ℤ),
    F (fun k => ∑ i ∈ range n, x i k * w i) =
    ∑ i ∈ range n, F (x i) * w i) ∧
  ∀ t, (∀ k, |t k| ≤ (4096:ℤ)) → |F t| ≤ (b:ℤ)*4096

namespace LinearBound
variable {b c : ℕ} {F G : (ℕ → ℤ) → ℤ}

theorem get (k : ℕ) : LinearBound 1 (fun x => x k) :=
  ⟨by intros; rfl,fun _ h => by simpa using h k⟩

theorem add (hf : LinearBound b F) (hg : LinearBound c G) :
    LinearBound (b+c) (fun x => F x + G x) := by
  refine ⟨fun x n w => by simp only [hf.1,hg.1,add_mul,sum_add_distrib],fun t ht => ?_⟩
  rw [Nat.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.2 _ ht) (hg.2 _ ht))

theorem scale (hf : LinearBound b F) {a : ℤ} (h : |a| ≤ c) :
    LinearBound (c*b) (fun x => a * F x) := by
  refine ⟨fun x n w => by simp only [hf.1,mul_sum,mul_assoc],fun t ht => ?_⟩
  rw [abs_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul h (hf.2 _ ht) (abs_nonneg _) (by positivity)

theorem sum {α : Type} [Fintype α] {f : α → (ℕ → ℤ) → ℤ}
    (h : ∀ i, LinearBound b (f i)) :
    LinearBound (Fintype.card α*b) (fun x => ∑ i, f i x) := by
  constructor
  · intro x n w
    simp only [sum_mul,fun i => (h i).1 x n w]
    rw [sum_comm]
  intro t ht
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum fun i _ => (h i).2 t ht).trans_eq ?_
  simp [mul_assoc]

theorem decode (hf : LinearBound b F) (hb : b ≤ 50000) (v : ℕ → ℕ)
    (hv : ∀ j, safe (v j)) (k : ℕ) (hk : k < 1024)
    (h : F (fun j => signed (v j)) = (radix:ℤ)^k) (i : ℕ) (hi : i < 1024) :
    F (fun j => unpack (v j) i) = if i=k then 1 else 0 := by
  let x (i j : ℕ) := unpack (v j) i
  let f (i : ℕ) := F (x i) - if i=k then 1 else 0
  have z : ∑ i ∈ range 1024, f i * (radix:ℤ)^i = 0 := by
    have e : F (fun j => ∑ i ∈ range 1024, x i j * (radix:ℤ)^i) = (radix:ℤ)^k :=
      (congrArg F (funext fun j => (signed_sum (hv j)).symm)).trans h
    unfold f
    simp only [sub_mul,sum_sub_distrib,← hf.1 x 1024 (fun i => (radix:ℤ)^i),ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq' _ k _]
    simp only [mem_range,hk,ite_true,e,sub_self]
  have lim (l : ℕ) (hl : l < 1024) : |f l| < (radix:ℤ) := by
    have g := hf.2 (x l) (fun j => unpack_bound (hv j) l hl)
    rw [abs_le] at g
    unfold f radix
    rw [abs_lt]
    split <;> norm_num <;> omega
  exact sub_eq_zero.mp (unique 1024 lim z i hi)
end LinearBound

end IntegralSlices.Circuit
