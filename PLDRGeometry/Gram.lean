module

public import Mathlib

@[expose] public section

/-! Coordinate model over the reals. Vectors are functions on finite types.
    A Gram matrix may come from any number of token positions. -/
noncomputable section
open Finset
namespace PLDR

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

def mean (x : I → ℝ) := (∑ i, x i) / (Fintype.card I : ℝ)
def center (x : I → ℝ) (i : I) := x i - mean x
def sq (x : I → ℝ) := ∑ i, (x i)^2
def distSq (x y : I → ℝ) := sq (fun i => x i - y i)
def gram (Q : S → I → ℝ) (i j : I) := ∑ t, Q t i * Q t j
def diag (D : I → I → ℝ) (i : I) := D i i
def delta (D : I → I → ℝ) (i j : I) := D i i + D j j - 2 * D i j

theorem sq_nonneg (x : I → ℝ) : 0 ≤ sq x := by
  unfold sq
  positivity

omit [Fintype I] in
theorem gram_symm (Q : S → I → ℝ) (i j : I) : gram Q i j = gram Q j i := by
  simp only [gram, mul_comm]

omit [Fintype I] in
theorem gram_dist (Q : S → I → ℝ) (i j : I) :
    delta (gram Q) i j = distSq (fun t => Q t i) (fun t => Q t j) := by
  unfold delta gram distSq sq
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by ring

omit [Fintype I] in
theorem anchor (D : I → I → ℝ) (i j : I) :
    D i j = (diag D i + diag D j - delta D i j) / 2 := by
  unfold diag delta
  ring

theorem center_eq_iff [Nonempty I] (x y : I → ℝ) :
    center x = center y ↔ ∃ c : ℝ, ∀ i, y i = x i + c := by
  constructor
  · intro h
    refine ⟨mean y - mean x, fun i => ?_⟩
    have e := congrFun h i
    unfold center at e
    linarith
  · rintro ⟨c, hc⟩
    have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
    have hm : mean y = mean x + c := by
      unfold mean
      simp only [hc, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    funext i
    unfold center
    rw [hm, hc]
    ring

def denom (ε : ℝ) (x : I → ℝ) :=
  Real.sqrt (sq x / (Fintype.card I : ℝ) + ε)
def radial (ε : ℝ) (x : I → ℝ) (i : I) := x i / denom ε x
def normalize (ε : ℝ) (γ β x : I → ℝ) (i : I) :=
  γ i * radial ε (center x) i + β i
def normalized (ε : ℝ) (γ β : I → ℝ) (D : I → I → ℝ) :=
  fun i => normalize ε γ β (D i)

theorem denom_pos {ε : ℝ} (he : 0 < ε) (x : I → ℝ) : 0 < denom ε x := by
  have := sq_nonneg x
  unfold denom
  positivity

theorem denom_sq {ε : ℝ} (he : 0 < ε) (x : I → ℝ) :
    denom ε x ^ 2 = sq x / (Fintype.card I : ℝ) + ε := by
  have := sq_nonneg x
  exact Real.sq_sqrt (by positivity)

theorem radial_sq {ε : ℝ} (he : 0 < ε) (x : I → ℝ) :
    sq (radial ε x) = sq x / (sq x / (Fintype.card I : ℝ) + ε) := by
  simp only [sq, radial, div_pow, ← Finset.sum_div]
  rw [denom_sq he]
  rfl

/-- Positive stabilizer makes radial normalization injective, including at zero. -/
theorem radial_injective {ε : ℝ} (he : 0 < ε) :
    Function.Injective (radial (I := I) ε) := by
  intro x y h
  have e := congrArg sq h
  rw [radial_sq he, radial_sq he] at e
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have heq := (div_eq_div_iff (by positivity) (by positivity)).mp e
  have hs : sq x = sq y := by
    apply mul_right_cancel₀ he.ne'
    linear_combination heq
  have hd : denom ε x = denom ε y := by simp only [denom, hs]
  funext i
  have hi := congrFun h i
  unfold radial at hi
  rw [hd] at hi
  exact (div_left_inj₀ (denom_pos he y).ne').mp hi

theorem sum_center [Nonempty I] (x : I → ℝ) : ∑ i, center x i = 0 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [center, mean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

def AtMostOneZero (γ : I → ℝ) : Prop :=
  ∀ i j, γ i = 0 → γ j = 0 → i = j

theorem radial_center_sum [Nonempty I] (ε : ℝ) (x : I → ℝ) :
    ∑ i, radial ε (center x) i = 0 := by
  simp only [radial, ← Finset.sum_div, sum_center, zero_div]

/-- In the zero-sum hyperplane a missing coordinate is determined by the rest. -/
theorem recover_coordinate {x y γ : I → ℝ} (hg : AtMostOneZero γ)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (h : ∀ i, γ i ≠ 0 → x i = y i) : x = y := by
  classical
  funext i
  by_cases hi : γ i = 0
  · have e : ∑ j, (x j - y j) = x i - y i := by
      apply sum_eq_single i
      · intro j _ hji
        exact sub_eq_zero.mpr (h j fun hj => hji (hg j i hj hi))
      · simp
    rw [sum_sub_distrib, hx, hy, sub_zero] at e
    exact sub_eq_zero.mp e.symm
  · exact h i hi

/-- On the zero-sum hyperplane a lower bound for all but one absolute gain
controls the whole vector. No division by the omitted gain is required. -/
theorem centered_gain_lower (v γ : I → ℝ) (j : I) {g : ℝ}
    (hg : 0 ≤ g) (lower : ∀ i, i ≠ j → g ≤ |γ i|) (hz : ∑ i, v i = 0) :
    g^2 * sq v ≤ (Fintype.card I : ℝ) * sq (fun i => γ i * v i) := by
  classical
  let rest := univ.erase j
  have count : (rest.card : ℝ) + 1 = Fintype.card I := by
    exact_mod_cast (card_erase_add_one (mem_univ j)).trans card_univ
  have other : ∑ i ∈ rest, v i = -v j :=
    eq_neg_of_add_eq_zero_left ((univ.sum_erase_add v (mem_univ j)).trans hz)
  have missing : (v j)^2 ≤ (rest.card : ℝ) * ∑ i ∈ rest, (v i)^2 := by
    simpa only [other, neg_sq] using
      (sq_sum_le_card_mul_sum_sq (s := rest) (f := v))
  have all : sq v ≤ (Fintype.card I : ℝ) * ∑ i ∈ rest, (v i)^2 := by
    rw [sq, ← univ.sum_erase_add (fun i => v i ^ 2) (mem_univ j), ← count,
        add_mul, one_mul, add_comm]
    exact add_le_add_left missing _
  have kept : g^2 * (∑ i ∈ rest, (v i)^2) ≤ sq (fun i => γ i * v i) := by
    rw [mul_sum]
    apply le_trans (b := ∑ i ∈ rest, (γ i * v i)^2)
    · refine sum_le_sum fun i hi => ?_
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (_root_.sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ hg (lower i (mem_erase.mp hi).1) 2
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => _root_.sq_nonneg _
  refine (mul_le_mul_of_nonneg_left all (_root_.sq_nonneg g)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left kept (by positivity)

theorem normalize_eq_iff [Nonempty I] {ε : ℝ} (he : 0 < ε) {γ : I → ℝ}
    (hg : AtMostOneZero γ) (β x y : I → ℝ) :
    normalize ε γ β x = normalize ε γ β y ↔ center x = center y := by
  constructor
  · intro h
    apply radial_injective he
    apply recover_coordinate hg (radial_center_sum _ _) (radial_center_sum _ _)
    intro i hi
    exact mul_left_cancel₀ hi (add_right_cancel (congrFun h i))
  · intro h
    funext i
    simp only [normalize, h]

def Offset (D E : I → I → ℝ) := ∃ c : ℝ, ∀ i j, E i j = D i j + c

theorem fiber_offset [Nonempty I] {ε : ℝ} (he : 0 < ε) {γ : I → ℝ}
    (hg : AtMostOneZero γ) (β : I → ℝ) {D E : I → I → ℝ}
    (hd : ∀ i j, D i j = D j i) (hf : ∀ i j, E i j = E j i) :
    normalized ε γ β D = normalized ε γ β E ↔ Offset D E := by
  constructor
  · intro h
    have hrow (i : I) : ∃ c : ℝ, ∀ j, E i j = D i j + c :=
      (center_eq_iff _ _).mp ((normalize_eq_iff he hg β _ _).mp (congrFun h i))
    obtain ⟨a⟩ := ‹Nonempty I›
    obtain ⟨c, hc⟩ := hrow a
    refine ⟨c, fun i j => ?_⟩
    obtain ⟨b, hb⟩ := hrow i
    linarith [hc i, hb a, hb j, hd i a, hf i a]
  · rintro ⟨c,hc⟩
    funext i
    exact (normalize_eq_iff he hg β _ _).mpr ((center_eq_iff _ _).mpr ⟨c, hc i⟩)

theorem offset_geometry [Nonempty I] (D E : I → I → ℝ) :
    Offset D E ↔ delta D = delta E ∧ center (diag D) = center (diag E) := by
  constructor
  · rintro ⟨c,hc⟩
    constructor
    · funext i j
      simp only [delta, hc]
      ring
    · exact (center_eq_iff _ _).mpr ⟨c, fun i => hc i i⟩
  · rintro ⟨hδ,hr⟩
    obtain ⟨c,hc⟩ := (center_eq_iff _ _).mp hr
    refine ⟨c, fun i j => ?_⟩
    rw [anchor E i j, anchor D i j, hc, hc, hδ]
    ring

/-- Theorem 3.1. The two equivalences share the middle proposition. -/
theorem gram_fiber_one_zero {T : Type} [Fintype T] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) {γ : I → ℝ} (hg : AtMostOneZero γ)
    (β : I → ℝ) (Q : S → I → ℝ) (R : T → I → ℝ) :
    (normalized ε γ β (gram Q) = normalized ε γ β (gram R) ↔ Offset (gram Q) (gram R)) ∧
    (Offset (gram Q) (gram R) ↔ delta (gram Q) = delta (gram R) ∧
      center (diag (gram Q)) = center (diag (gram R))) :=
  ⟨fiber_offset he hg β (gram_symm Q) (gram_symm R), offset_geometry _ _⟩

/-- The special case with all gains nonzero. -/
theorem gram_fiber {T : Type} [Fintype T] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) {γ : I → ℝ} (hg : ∀ i, γ i ≠ 0)
    (β : I → ℝ) (Q : S → I → ℝ) (R : T → I → ℝ) :
    (normalized ε γ β (gram Q) = normalized ε γ β (gram R) ↔ Offset (gram Q) (gram R)) ∧
    (Offset (gram Q) (gram R) ↔ delta (gram Q) = delta (gram R) ∧
      center (diag (gram Q)) = center (diag (gram R))) :=
  gram_fiber_one_zero he (γ := γ) (fun i _ hi _ => (hg i hi).elim) β Q R

omit [Fintype J] in
theorem shared_map {D E : I → I → ℝ} {ε : ℝ} {γ β : I → ℝ}
    (φ : (I → ℝ) → J → ℝ) (h : normalized ε γ β D = normalized ε γ β E) :
    φ ∘ normalized ε γ β D = φ ∘ normalized ε γ β E :=
  congrArg (fun U => φ ∘ U) h

/-- A two-coordinate contrast bounds the least squared stretch from above.
The expression uses a vector of squared norm two, avoiding a choice of square root. -/
theorem centered_gain_pair (γ : I → ℝ) (i j : I) (hij : i ≠ j) :
    ∃ v : I → ℝ, (∑ k, v k) = 0 ∧ PLDR.sq v = 2 ∧
      PLDR.sq (fun k => γ k * v k) = (γ i)^2 + (γ j)^2 := by
  classical
  let v := fun k : I => (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)
  have expand (g : I → ℝ) : PLDR.sq (fun k => g k * v k) = g i ^ 2 + g j ^ 2 := by
    have eq (k : I) : (g k * v k)^2 =
        (if k = i then g k ^ 2 else 0) + (if k = j then g k ^ 2 else 0) := by
      by_cases hi : k = i
      · subst k
        simp [v, hij]
      · by_cases hj : k = j <;> simp [v, hi, hj, hij.symm]
    simp only [PLDR.sq, eq, Finset.sum_add_distrib]
    simp
  exact ⟨v, by simp [v, Finset.sum_sub_distrib],
    by have h := expand (fun _ => 1)
       norm_num at h
       exact h, expand γ⟩

end PLDR
