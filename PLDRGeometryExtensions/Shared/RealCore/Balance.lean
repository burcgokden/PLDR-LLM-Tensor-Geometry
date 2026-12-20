module

public import RealCore.Definitions

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! Partial traces and first-input translations for the symmetric Gram slices.
For d features, the density p is the slice dimension divided by d².
The diagonal-block formulas are supplied in an adapted orthonormal basis. -/
noncomputable section
namespace PLDR.Wires
open Matrix Finset

variable {I K : Type} [Fintype I] [DecidableEq I]

abbrev PairMatrix (I : Type) := Matrix (I × I) (I × I) ℝ

/-- Contract the first feature pair, leaving a scalar matrix on the second. -/
def Balanced (T : PairMatrix I) (p : ℝ) : Prop :=
  ∀ j l, (∑ i, T (i,j) (i,l)) = if j = l then Fintype.card I * p else 0

/-- The symmetric projector has weights 1 on the diagonal, 1/2 off it. -/
theorem symmetric_balance (T : PairMatrix I) (d : ℝ) (hd : d = Fintype.card I)
    (hdpos : 0 < d)
    (entries : ∀ i j l, T (i,j) (i,l) =
      if j = l then (1:ℝ)/2 + (if i = j then 1/2 else 0) else 0) :
    Balanced T ((d*(d+1)/2)/d^2) := by
  intro j l
  by_cases h : j = l
  · subst l
    simp [entries, Finset.sum_add_distrib, ← hd]
    field_simp
  · simp [entries, h]

/-- In the centered case none denotes the constant feature direction.
The two mixed weights correspond to scaling on the second input. -/
def diagonalWeight (d : ℝ) : Option I → Option I → ℝ
  | none, none => 0
  | none, some _ => (d-2)/(2*d)
  | some _, none => (d+2)/(2*d)
  | some i, some j => 1/2 + if i = j then 1/2 else 0

theorem centered_balance (T : PairMatrix (Option I))
    (d : ℝ) (hd : d = Fintype.card I + (1:ℝ)) (h3 : 3 ≤ d)
    (entries : ∀ i j l, T (i,j) (i,l) = if j = l then diagonalWeight d i j else 0) :
    Balanced T ((d*(d+1)/2-1)/d^2) := by
  intro j l
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, ← hd]
  by_cases h : j = l
  · subst l
    have hc : (Fintype.card I : ℝ) = d-1 := by linarith
    have hdpos : 0 < d := by linarith
    simp only [entries, ite_true, Fintype.sum_option]
    cases j <;> simp [diagonalWeight, sum_add_distrib, hc] <;> field_simp <;> ring
  · simp [entries,h]

/-- Regroup two copies so row words and column words each stay at their site. -/
def regroup (T : PairMatrix I) (U : PairMatrix K) : PairMatrix (I × K) :=
  Matrix.of fun a b => T (a.1.1,a.2.1) (b.1.1,b.2.1) * U (a.1.2,a.2.2) (b.1.2,b.2.2)

theorem balanced_product [Fintype K] [DecidableEq K] {T : PairMatrix I} {U : PairMatrix K}
    {p q : ℝ} (ht : Balanced T p) (hu : Balanced U q) : Balanced (regroup T U) (p*q) := by
  rintro ⟨j,a⟩ ⟨l,b⟩
  simp only [regroup, of_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
    ← Finset.sum_mul, ht j l, hu a b, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul]
  by_cases h : j = l <;> by_cases k : a = b <;> simp [h,k]
  ring

abbrev Signed (I : Type) := Equiv.Perm I × (I → Bool)
def polarity (b : Bool) : ℝ := if b then -1 else 1

/-- A signed permutation and its transpose act on the first input only. -/
def translateFirst (T : PairMatrix I) (g : Signed I) : PairMatrix I :=
  Matrix.of fun a b => polarity (g.2 a.1) * polarity (g.2 b.1) *
    T (g.1 a.1,a.2) (g.1 b.1,b.2)

private theorem polarity_sq (b : Bool) : polarity b * polarity b = 1 := by
  cases b <;> norm_num [polarity]

/-- Pair the terms of an off-diagonal block by flipping one Boolean sign. -/
theorem sign_sum (i k : I) :
    (∑ s : I → Bool, polarity (s i) * polarity (s k)) =
      if i = k then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : i = k
  · subst k
    simp [polarity_sq]
  rw [ite_eq_right h]
  let flip : Equiv.Perm (I → Bool) :=
    Equiv.piCongrRight fun a => if a = i then Equiv.swap true false else Equiv.refl Bool
  let f (s : I → Bool) := polarity (s i) * polarity (s k)
  have cancel (s : I → Bool) : f (flip s) = -f s := by
    have hn : polarity (Equiv.swap true false (s i)) = -polarity (s i) := by
      cases s i <;> simp [polarity]
    simp [flip, f, Equiv.piCongrRight, Ne.symm h, hn]
  have e := Equiv.sum_comp flip f
  simp_rw [cancel, sum_neg_distrib] at e
  change ∑ s, f s = 0
  linarith

/-- Under a uniform permutation the image of a fixed coordinate is uniform. -/
theorem permutation_sum (i : I) (f : I → ℝ) :
    (Fintype.card I : ℝ) * (∑ g : Equiv.Perm I, f (g i)) =
      (Fintype.card (Equiv.Perm I) : ℝ) * ∑ a, f a := by
  have same (k : I) : ∑ g : Equiv.Perm I, f (g k) = ∑ g : Equiv.Perm I, f (g i) := by
    simpa [Equiv.Perm.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap i k)) (fun g : Equiv.Perm I => f (g i))
  calc
    _ = ∑ k : I, ∑ g : Equiv.Perm I, f (g k) := by simp_rw [same]; simp
    _ = ∑ g : Equiv.Perm I, ∑ k : I, f (g k) := sum_comm
    _ = _ := by simp_rw [fun g : Equiv.Perm I => Equiv.sum_comp g f]; simp

theorem signed_average [Nonempty I] {T : PairMatrix I} {p : ℝ} (hb : Balanced T p) :
    ∑ g : Signed I, translateFirst T g =
      ((Fintype.card (Signed I) : ℝ) * p) • (1 : PairMatrix I) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, translateFirst, Matrix.of_apply,
    ← Finset.sum_mul, sign_sum]
  by_cases hi : i = k
  · subst k
    simp only [ite_true, ← Finset.mul_sum]
    have h := permutation_sum i (fun a => T (a,j) (a,l))
    rw [hb j l] at h
    apply mul_left_cancel₀ (show (Fintype.card I : ℝ) ≠ 0 by positivity)
    rw [mul_left_comm, h]
    by_cases hj : j = l <;> simp [hj, Signed, Fintype.card_prod]
    ring
  · simp [hi]

omit [DecidableEq I] in
/-- Signed reindexing preserves the orthogonal projector identities. -/
theorem translated_projector {T : PairMatrix I} (ht : Tᵀ = T) (hs : T*T = T) (g : Signed I) :
    (translateFirst T g)ᵀ = translateFirst T g ∧
      translateFirst T g * translateFirst T g = translateFirst T g := by
  let σ := Equiv.prodCongr g.1 (Equiv.refl I)
  constructor
  · ext a b
    have h : T (σ b) (σ a) = T (σ a) (σ b) := congrArg (fun M => M (σ a) (σ b)) ht
    simp only [translateFirst, transpose_apply, of_apply]
    rw [mul_comm (polarity (g.2 b.1))]
    exact congrArg (_ * ·) h
  · ext a b
    let f (k : I × I) := T (σ a) k * T k (σ b)
    have e : ∑ k, f (σ k) = T (σ a) (σ b) := by
      rw [Equiv.sum_comp σ f]
      exact congrArg (fun M => M (σ a) (σ b)) hs
    rw [Matrix.mul_apply]
    change _ = polarity (g.2 a.1) * polarity (g.2 b.1) * T (σ a) (σ b)
    rw [← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [translateFirst, of_apply, f, σ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    linear_combination (polarity (g.2 a.1) * polarity (g.2 b.1) *
      T (g.1 a.1,a.2) (g.1 k.1,k.2) * T (g.1 k.1,k.2) (g.1 b.1,b.2)) *
      polarity_sq (g.2 k.1)

end PLDR.Wires
