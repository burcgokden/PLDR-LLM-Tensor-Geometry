module

public import PLDRGeometry.Blocks

@[expose] public section

/-! Interface to wire restrictions for Appendix A. The cost bound on a sum
and the correlation bound are the two external spectral inputs. The remaining
rules describe a single shared label and a diagonal local operation. -/
noncomputable section
open Finset PLDR.Wires
namespace PLDR.Coding

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

/-- For a feature label i, the remaining indices are the second feature
label and two copies of the ordered token pair. The normalizing factor
gives every row norm one. -/
def dense (I L : Type) [DecidableEq I] [DecidableEq L] [Fintype L]
    (i : I) (j : I × L × L) : ℝ :=
  if i = j.1 ∧ j.2.1 = j.2.2 then (Real.sqrt (Fintype.card L))⁻¹ else 0

theorem dense_unit {L : Type} [DecidableEq L] [Fintype L] [Nonempty L] (i : I) :
    sq (dense I L i) = 1 := by
  have h : (Fintype.card L : ℝ) ≠ 0 := by positivity
  simp [sq, dense, Fintype.sum_prod_type, ite_pow, ite_and,
    Real.sq_sqrt, h]

omit [DecidableEq I] in
theorem dotF_pos {X Y : I → J → ℝ} (h : 0 < dotF X Y) : 0 < frobSq X := by
  by_contra! hs
  have hi (i : I) : sq (X i) ≤ 0 :=
    (single_le_sum (f := fun j => sq (X j)) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hs
  have hzero (i j) : X i j = 0 := by
    have hle := (single_le_sum (f := fun k => X i k ^ 2)
      (fun _ _ => _root_.sq_nonneg _) (mem_univ j)).trans (hi i)
    exact sq_eq_zero_iff.mp (le_antisymm hle (_root_.sq_nonneg _))
  simp [dotF,hzero] at h

/-- At a fixed block length, interpret feasible X c m as a sum of at most m
local restrictions of wire products, each product costing at most c. The three
sites are query, key and output. The query-to-output and key-to-output token
wires together cost base. A feature wire between the inputs costs ell per bit.
The array indices merely store coordinates. Feasibility requires a separate
linear map at each site. The predicate and the rules below are hypotheses. -/
structure WireLaw (u : I → J → ℝ) (base ell W : ℝ) where
  feasible : (I → J → ℝ) → ℝ → ℕ → Prop
  H : (I → J → ℝ) → ℝ
  length : ∀ {X c m}, feasible X c m → 0 ≤ c
  one : ∀ S : Finset I, S.Nonempty → feasible (mask S u) (base + ell * bits S.card) 1
  localScale : ∀ {X c m}, feasible X c m → ∀ v, feasible (scale v X) c m
  sumBound : ∀ {X c m}, feasible X c m → 0 < m → 0 < frobSq X → H X ≤ c + W * bits m
  correlation : ∀ (S : Finset I), S.Nonempty → ∀ X, 0 < dotF X (mask S u) →
    base + ell * bits S.card -
      W * bits (frobSq X * frobSq (mask S u) / dotF X (mask S u) ^ 2) ≤ H X

variable {u : I → J → ℝ} {base ell W : ℝ}

theorem fixed_penalty (law : WireLaw u base ell W) (hw : 0 ≤ W)
    (hu : ∀ i, sq (u i) = 1) {X : I → J → ℝ} {c : ℝ} {m : ℕ}
    (hf : law.feasible X c m) (hm : 0 < m) (S : Finset I) (hs : S.Nonempty)
    (he : 2 * errSq X (mask S u) ≤ S.card) :
    base + ell * bits S.card - W * bits 2 ≤ c + W * bits m := by
  rw [← mask_sq u hu] at he
  have hp : 0 < frobSq (mask S u) := by rw [mask_sq u hu]; exact_mod_cast card_pos.mpr hs
  obtain ⟨hd,hb⟩ := cosine_bound _ _ hp he
  have hx := dotF_pos hd
  have hlog : bits (frobSq X * frobSq (mask S u) / dotF X (mask S u)^2) ≤ bits 2 :=
    (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by norm_num)).mpr
      ((div_le_iff₀ (by positivity)).mpr hb)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hlog hw) _).trans
    ((law.correlation S hs _ hd).trans (law.sumBound hf hm hx))

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (P : Source A)

def target (u : Word A n → J → ℝ) := scale (Real.sqrt ∘ P.prob) u

omit [DecidableEq A] in
theorem target_unit (u : Word A n → J → ℝ) (hu : ∀ i, sq (u i) = 1) :
    frobSq (target P u) = 1 := by
  unfold target scale frobSq
  simp only [Function.comp_apply,mul_sq_sum,Real.sq_sqrt (P.prob_pos _).le,hu,mul_one]
  exact P.mass _

variable {b δ : ℝ}

/-- Any good approximation gives a large calibrated wire after one local
rescaling. Only a constant lower bound on the cosine is necessary. -/
theorem converse (u : Word A n → J → ℝ) (hu : ∀ i, sq (u i) = 1)
    (law : WireLaw u (n*b) ell W) (hw : 0 ≤ W) (hl : 0 ≤ ell)
    (tail : (∑ i ∈ (P.typical n δ)ᶜ, P.prob i) ≤ 1/4)
    {X : Word A n → J → ℝ} {c : ℝ} {m : ℕ}
    (hf : law.feasible X c m) (hm : 0 < m) (he : errSq X (target P u) ≤ 1/8) :
    n*b + ell * ((n:ℝ)*(P.entropy-δ)-1) - W * bits 2 ≤ c + W * bits m := by
  let e i := distSq (X i) (target P u i)
  let S := (P.typical n δ).filter fun i => 2 * e i ≤ P.prob i
  have hg : 1 ≤ 2 * ∑ i ∈ S, P.prob i :=
    good_mass P.prob e (fun _ => sq_nonneg _) (P.mass n) _ tail he
  obtain ⟨hs,hlow⟩ := P.typical_lower S (filter_subset _ _) hg
  obtain ⟨v,hv⟩ := rescale_good u X S P.prob P.prob_pos
    (fun i hi => (mem_filter.mp hi).2)
  have bound := fixed_penalty law hw hu (law.localScale hf v) hm S hs hv
  linarith only [bound, mul_le_mul_of_nonneg_left hlow hl]

theorem achievability (u : Word A n → J → ℝ) (hu : ∀ i, sq (u i) = 1)
    (law : WireLaw u (n*b) ell W) (hl : 0 ≤ ell)
    (tail : (∑ i ∈ (P.typical n δ)ᶜ, P.prob i) ≤ 1/4) :
    let T := P.typical n δ
    let c := n*b + ell * bits T.card
    c ≤ (n:ℝ) * (b + ell * (P.entropy + δ)) ∧
    ∃ X, law.feasible X c 1 ∧ errSq X (target P u) = ∑ i ∈ Tᶜ, P.prob i := by
  let T := P.typical n δ
  have hs : T.Nonempty := by
    by_contra hn
    have hm := P.mass n
    rw [show P.typical n δ = ∅ from not_nonempty_iff_eq_empty.mp hn,compl_empty,hm] at tail
    norm_num at tail
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (P.typical_upper hs) hl]
  · exact ⟨_, law.localScale (law.one T hs) (Real.sqrt ∘ P.prob),
      truncate_error u hu T P.prob P.prob_pos⟩

end PLDR.Coding
