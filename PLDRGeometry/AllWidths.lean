module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Scalar steps in the one-edge dimension theorem.
   The rank and probability inequalities are hypotheses, and the rounding
   lemma takes the two defining inequalities of the ceiling as inputs. This file does not formalize the matrix proof. -/
namespace PLDR.AllWidths

theorem thresholds :
    (48 : ℚ) < (15/14)^128 * (3/10)^4 ∧
    (48 : ℚ) < (19/10)^7 * (19/20)^4 ∧
    6 * 2^6 < (385 : ℕ) := by
  norm_num

theorem rectangular
    (l R h n q a τ : ℝ)
    (hl : 0 ≤ l) (hn : 0 ≤ n)
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hcap : h ≤ R * ((1-τ)*a + τ*a^2))
    (hrows : n ≤ q*τ) (hcols : q*n ≤ l*R) :
    q*n*(1-a) + n^2*a*(1-a) ≤ l*(R-h) := by
  have h0 : 0 ≤ (1-a)*(1+τ*a) := mul_nonneg (by linarith) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hcols h0
  have h2 := mul_le_mul_of_nonneg_left hcap hl
  have h3 := mul_le_mul_of_nonneg_right hrows
      (show 0 ≤ n*a*(1-a) from mul_nonneg (by positivity) (by linarith))
  linarith only [h1,h2,h3]

theorem rounding (β τ L : ℝ) (hβ : 1 ≤ β) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hl : 1 + 6*β / τ^2 ≤ L) (hu : L < 1 + 6*β / τ^2 + 1) :
    6*β ≤ (L-1)*τ^2 ∧ L*τ^2 ≤ 8*β := by
  have hsq : 0 < τ^2 := by positivity
  have hcap : τ^2 ≤ 1 := by nlinarith
  constructor
  · exact (div_le_iff₀ hsq).mp (by linarith)
  · have h : (L-2)*τ^2 < 6*β := (lt_div_iff₀ hsq).mp (by linarith)
    linarith

-- The upper bound on the dimension of the derivative image gives the
-- strict inequality used by the uniform contradiction. Here V denotes
-- min(2*α*x, 1-H) and s is the dimension of the joint image.
theorem normalize_count (n t u s L V H c : ℝ)
    (hn : 0 < n) (hc : 0 < c) (hs : t+u=n)
    (h : n^2*(1-H) ≤ n*t+t*(u-s)-1+L*(n^2/c)*V) :
    (1-u/n)*(s/n) < H-(u/n)^2+L/c*V := by
  have hclear : c*(n^2*(1-H)-(n*t+t*(u-s)-1)) ≤ L*n^2*V := by
    have hdiv : n^2*(1-H)-(n*t+t*(u-s)-1) ≤ L*n^2*V/c := by
      rw [mul_div_right_comm, mul_div_assoc]
      linarith
    linarith only [(le_div_iff₀ hc).mp hdiv]
  have hlt : c*(n-u)*s < (H*n^2-u^2)*c + L*V*n^2 := by
    subst n
    linarith only [hclear, hc]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ n^2*c by positivity)
  have hleft : n^2*c*((1-u/n)*(s/n)) = c*(n-u)*s := by
    field_simp
  have hright : n^2*c*(H-(u/n)^2+L/c*V) = (H*n^2-u^2)*c+L*V*n^2 := by
    field_simp
  rw [hleft, hright]
  exact hlt

theorem uniform_contradiction
    (c α β τ L a b x z H : ℝ)
    (hc : 0 < c) (hα : 1 ≤ α)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hL : 0 < L) (hLlo : 6*β ≤ (L-1)*τ^2) (hLhi : L*τ^2 ≤ 8*β)
    (hbig : 48*α*β ≤ c*τ^4)
    (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hinc : x+(L-1)*z ≤ b) (hstep : L*z ≤ b)
    (h0 : a^2 < H)
    (h1 : H ≤ (1-τ)*a + τ*a^2)
    (h2 : H ≤ b + β*z)
    (h3 : H ≤ (1-τ)*b + τ*b^2 + 2*β*z)
    (hcount : (1-a)*b < H-a^2 + L/c * min (2*α*x) (1-H)) :
    False := by
  have ht2 : 0 < τ^2 := by positivity
  have ht : τ^2 ≤ τ := by nlinarith only [hτ,hτ1]
  have hratio : 6*α*(L/c) ≤ τ^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    apply le_of_mul_le_mul_right _ ht2
    have h := mul_le_mul_of_nonneg_left hLhi (show 0 ≤ 6*α by linarith)
    linarith only [h,hbig]
  have hr : 0 ≤ L/c := by positivity
  have hr2 : 6*(L/c) ≤ τ^2 := by
    linarith only [hratio,mul_le_mul_of_nonneg_right hα hr]
  by_cases hcase : τ/3 ≤ 1-a
  · have h4 : (1-a)*b < H-a^2 + L/c * (2*α*x) :=
      lt_of_lt_of_le hcount (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hr))
    have h5 : H - a^2 ≤ (1-τ)*(1-a)*b + 2*β*z := by
      have m := mul_nonneg (show 0 ≤ a-b by linarith)
                          (show 0 ≤ a+τ*b by positivity)
      linarith only [h3,m]
    have h6 := mul_le_mul_of_nonneg_right hLlo hz
    have h7 := mul_le_mul_of_nonneg_right hinc ht2.le
    have h8 := mul_le_mul_of_nonneg_right hratio hx
    have h9 := mul_le_mul_of_nonneg_right hcase (show 0 ≤ τ*b by positivity)
    linarith only [h4,h5,h6,h7,h8,h9]
  · have h4 : (1-a)*b < H-a^2 + L/c * (1-H) :=
      lt_of_lt_of_le hcount (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hr))
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-L/c by linarith)
    have h6 : b < (1-τ)*a + (L/c)*(1+τ*a) := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-a by linarith)
      linarith only [h4,h5]
    have h7 : b < (1-τ)*a + τ^2/3 := by
      have hprod : τ*a ≤ 1 := by nlinarith only [hτ,hτ1,ha,ha1]
      linarith only [h6,hr2,mul_le_mul_of_nonneg_left hprod hr]
    have h8 : a^2 < b + τ^2*b/6 := by
      linarith only [h0,h2,mul_le_mul_of_nonneg_right hLlo hz,
        mul_le_mul_of_nonneg_left hstep ht2.le, mul_nonneg hz ht2.le]
    have h9 : (1-τ)*a + τ^2/3 ≤ a^2 - a*τ^2/6 := by
      have hgap : 2*τ/3 - τ^2/6 ≤ a-(1-τ)-τ^2/6 := by linarith
      have hA : 2/3 ≤ a := by linarith
      have hpos : 0 ≤ 2*τ/3 - τ^2/6 := by linarith
      linarith only [ht, mul_le_mul_of_nonneg_right hA hpos,
                     mul_le_mul_of_nonneg_left hgap ha]
    linarith only [h7,h8,h9,mul_le_mul_of_nonneg_right hba ht2.le]

end PLDR.AllWidths
