module

public import SliceCore.Triple

/-! Sharp label counts for the integral presentation. Width is d+2. -/
@[expose] public section
noncomputable section
open Matrix
namespace IntegralSlices

def count (d : ℕ) (c : Bool) : ℕ := (d+2)*(d+3)/2 - (if c then 1 else 0)

def ceiling (d : ℕ) (c : Bool) (N : ℕ) : ℕ :=
  ((d+2)^N * (d+2)^N + count d c ^ N - 1) / count d c ^ N

def Realizes (d : ℕ) (c : Bool) (N m : ℕ) : Prop :=
  Covers (words (block d c) N) (Fin m) (Fin N → Index d)

theorem positive (d : ℕ) (c : Bool) : 0 < count d c := by
  unfold count
  have : 6 ≤ (d+2)*(d+3) := by nlinarith
  split <;> omega

theorem ceiling_le (d N m : ℕ) (c : Bool) :
    ceiling d c N ≤ m ↔ (d+2)^N * (d+2)^N ≤ m * count d c ^ N := by
  have hp : 0 < count d c ^ N := Nat.pow_pos (positive d c)
  rw [ceiling, Nat.div_le_iff_le_mul hp]
  omega

variable {d k N m q : ℕ} {c : Bool}

theorem Rect.realize (h : Rect (words (block d c) N) m q)
    (hq : (d+2)^N ≤ q) : Realizes d c N m := by
  let e : (Fin N → Index d) ≃ Fin ((d+2)^N) :=
    Fintype.equivOfCardEq (by simp [Index])
  exact Covers.rows (h.trim hq) e.toEmbedding

/-- The output obstruction applies to every family of integer left maps. -/
theorem necessary (h : Realizes d c N m) : ceiling d c N ≤ m := by
  classical
  obtain ⟨A,hA⟩ := (covers_iff _).mp h
  obtain ⟨Y,hY⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have le := (Matrix.rank_mul_le_left (system (words (block d c) N) A) Y).trans (system (words (block d c) N) A).rank_le_card_width
  rw [hY, Matrix.rank_one] at le
  rw [ceiling_le]
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Index, slots, count] using le

/-- Rectangular growth can be iterated without spending any more labels. -/
theorem iterate_rect {O I : Type} [Fintype I] [Fintype O] (V : Slice O I)
    (g : ℕ → ℕ) (hg : ∀ m, 2 ≤ m → 2 ≤ g m)
    (hs : ∀ m, 2 ≤ m → Rect V m (g m)) (N m : ℕ) (hm : 2 ≤ m) :
    Rect (words V N) m (g^[N] m) := by
  induction N generalizing m with
  | zero => exact Rect.zeroPower V m
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hs _ hm).step (ih _ (hg _ hm))

theorem repeated_cover (d N : ℕ) (c : Bool) : Realizes d c N (2^N) := by
  suffices Rect (words (block d c) N) (2^N) ((d+2)^N) from this.realize le_rfl
  suffices ∀ n a, Rect (words (block d c) n) (a*2^n) (a*(d+2)^n) by
    simpa using this N 1
  intro n
  induction n with
  | zero => intro a; simpa using Rect.zeroPower (block d c) a
  | succ n ih =>
    intro a
    have e := (pair_base d c).scale (a*2^n)
    have k := ih (a*(d+2))
    rw [show a*(d+2)*2^n = a*2^n*(d+2) by ring] at k
    simpa only [pow_succ, mul_assoc, mul_comm (d+2) ((d+2)^n)] using e.step k

theorem odd_rect (hw : d+2 = 2*k+1) (hm : 2 ≤ m) (N : ℕ) :
    Rect (words (block d false) N) m (m*(k+1)^N) := by
  induction N generalizing m with
  | zero => simpa using Rect.zeroPower (block d false) m
  | succ n ih =>
    have hg : 2 ≤ m*(k+1) := by nlinarith
    rw [pow_succ',← Nat.mul_assoc]
    exact (odd_step d k m hw hm).step (ih hg)

/-- For every odd ordinary width at least three the dimension obstruction
is sufficient at every power. No numerical case split or sieve is needed. -/
theorem odd_exact (d k N m : ℕ) (hw : d+2 = 2*k+1) :
    Realizes d false N m ↔ ceiling d false N ≤ m := by
  refine ⟨necessary,fun h => ?_⟩
  rw [ceiling_le] at h
  have eq : count d false = (k+1)*(d+2) := by
    simp only [count, Bool.false_eq_true, ite_false, Nat.sub_zero]
    rw [show d+3 = (k+1)*2 by omega,← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2),
      Nat.mul_comm]
  rw [eq, Nat.mul_pow, ← Nat.mul_assoc,
    Nat.mul_le_mul_right_iff (show 0 < (d+2)^N by positivity)] at h
  by_cases hn : N = 0
  · subst N
    exact (Rect.zeroPower _ m).realize (by simpa using h)
  have hm : 2 ≤ m := by
    have lt := Nat.pow_lt_pow_left (show k+1 < d+2 by omega) hn
    by_contra! e
    have : m*(k+1)^N ≤ 1*(k+1)^N := Nat.mul_le_mul_right _ (by omega)
    omega
  exact (odd_rect hw hm N).realize h

end IntegralSlices
