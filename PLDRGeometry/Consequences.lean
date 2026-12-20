module

public import Mathlib
public import PLDRGeometry.WireRate

@[expose] public section

/-! Exact finite conclusions and real scalar consequences of the price laws. -/
namespace PLDR.Consequences
open Filter Topology

/-- Feasibility and cut are separate inputs to the exact minimum. -/
theorem ceiling_of_cut (m n r : ℕ) (hr : 0 < r) (cut : n ≤ m * r)
    (achieve : m ≤ (n+r-1)/r) : m = (n+r-1)/r := by
  apply Nat.le_antisymm achieve
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.succ_mul]
  omega

theorem rounded_rate (m : ℕ → ℕ) (a : ℝ) (ha : 1 ≤ a)
    (ceil : ∀ n : ℕ, a^n ≤ (m n : ℝ) ∧ (m n : ℝ) < a^n + 1) :
    Tendsto (fun n => Wires.bits (m n) / (n : ℝ)) atTop (𝓝 (Wires.bits a)) := by
  apply Wires.wire_rate m (K := 2) (by linarith) (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ⟨(ceil n).1, (ceil n).2.le.trans ?_⟩
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 1 ≤ a^n := one_le_pow₀ ha
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr h)]

theorem strict_rank_gap (d r : ℝ) (hd : 3 ≤ d)
    (hr : d*(d+1)/2 - 1 ≤ r) : (d+1)^2 < 4*r := by
  nlinarith

/-- Subtract three auxiliary wire costs after the marginal entropies
have been equalized to B. The tight-support law is external. -/
theorem entropy_balance (a b c x y z B : ℝ) :
    (a+b+c)*B - ((a+b)*((B-x-y+z)/2) + (a+c)*((B-x-z+y)/2)
      + (b+c)*((B-y-z+x)/2)) = a*x + b*y + c*z := by ring

theorem mask_gap (a b c feature hI hJ hIJ : ℝ) :
    (feature + (a+c)*hI + (b+c)*hJ) - (feature + a*hI + b*hJ + c*hIJ)
      = c*(hI+hJ-hIJ) := by ring

theorem middle_mask (a b hi hj hij : ℝ) :
    a*hi+b*hj+0*hij = (a+0)*hi+(b+0)*hj := by ring

theorem distortion_cap (n q θ loss : ℝ) (hn : 0 < n)
    (h : θ*n-loss ≤ q) : 1-q/n ≤ 1-θ+loss/n := by
  field_simp [hn]
  linarith
/-- For a component known to each endpoint, all three entropies split
as the component entropy plus a conditional entropy. The coding and
extraction steps establishing the upper bound are separate. -/
theorem component_gap (a b c x y z h : ℝ) :
    (a+b+c)*h + (a+c)*x + (b+c)*y -
      (a*(x+h) + b*(y+h) + c*(z+h)) = c*(x+y-z) := by ring

/-- In Theorem A.2 restrict the two vertex types to the active vertices of
one component. Clearing the uniform edge law denominators gives the product
of the two degrees on the right. The entropy argument is separate. -/
theorem uniform_component_iff {I K : Type} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] (A : Finset (I × K))
    (hr : ∀ i, ∃ j, (i,j) ∈ A) (hc : ∀ j, ∃ i, (i,j) ∈ A) :
    (∀ (i : I) (j : K), (if (i,j) ∈ A then A.card else 0) =
      (Finset.univ.filter (fun y => (i,y) ∈ A)).card *
      (Finset.univ.filter (fun x => (x,j) ∈ A)).card) ↔ A = Finset.univ := by
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    rintro ⟨i,j⟩
    by_contra hij
    obtain ⟨y, hy⟩ := hr i
    obtain ⟨x, hx⟩ := hc j
    have hp : 0 < (Finset.univ.filter (fun b => (i,b) ∈ A)).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    have hq : 0 < (Finset.univ.filter (fun a => (a,j) ∈ A)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have he := h i j
    rw [ite_eq_right hij] at he
    exact (Nat.ne_of_gt (Nat.mul_pos hp hq)) he.symm
  · rintro rfl i j
    simp [Fintype.card_prod, Nat.mul_comm]

/-- Decompose a paired risk difference at a common reference penalty. -/
theorem tuned_gain (base extra : ℝ → ℝ) (u v : ℝ) :
    base u - extra v = (base u - extra u) + (extra u - extra v) := by ring

/-- Entropy bookkeeping for a deterministic edge label. The coding
    argument and the chain rule for entropy are separate. -/
theorem edge_label_gap (A B C hU hI hJ hIJ x y z : ℝ) (h : hIJ = hU + z) :
    (A+B+C)*hU + (A+C)*x + (B+C)*y - (A*hI + B*hJ + C*hIJ) =
      A*(hU+x-hI) + B*(hU+y-hJ) + C*(x+y-z) := by
  rw [h]
  ring

/-- Scalar limit given subadditivity, tight support and interpolation bounds. -/
theorem pivot_price (D r : ℕ) (p q h₂ h₃ : ℝ)
    (joint : Wires.bits r ≤ h₂ + h₃)
    (tight : (Wires.bits r + h₂ + h₃) / 2 ≤ q)
    (interp : ∀ n : ℕ, 0 < n → (n : ℝ) * q ≤ n * p +
        (3/2) * Wires.bits ((D*n+1 : ℕ) : ℝ)) : Wires.bits r ≤ p := by
  have hl := Wires.wire_rate (fun n => D*n+1) (a := 1) (K := (D : ℝ)+1)
    zero_lt_one (by positivity) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      rw [one_pow]
      constructor <;> nlinarith)
  have hz : Wires.bits 1 = 0 := by simp [Wires.bits, Real.logb]
  rw [hz] at hl
  have hlim := hl.const_mul (3/2 : ℝ)
  rw [mul_zero] at hlim
  have h : q - p ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    linarith [interp n hn]
  linarith

/-- An input rank satisfying the price cut has size at most three below two bits. -/
theorem rank_lt_two_bits (r : ℕ) (p : ℝ) (cut : Wires.bits r ≤ p)
    (cheap : p < 2) : r ≤ 3 := by
  by_contra! h
  have h4 : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  have mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4
  have four : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    rw [Real.logb_self_eq_one (by norm_num)]
    norm_num
  unfold Wires.bits at cut
  linarith

/-- Expand the common mutual information as hIJ - z. The inputs are real scalars. -/
theorem stochastic_label_gap (A B C hI hJ hIJ x y z : ℝ) :
    (A+B+C)*(hIJ-z) + (A+C)*x + (B+C)*y - (A*hI + B*hJ + C*hIJ) =
      A*((hIJ-z)-(hI-x)) + B*((hIJ-z)-(hJ-y)) + C*(x+y-z) := by ring

/-- Two complete squares, then their bridge. Both vertex sets start at zero. -/
def bridgeEdges : List (ℕ × ℕ) :=
  [(0,0),(0,1),(1,0),(1,1),(2,2),(2,3),(3,2),(3,3),(0,2)]

/-- Edge kinds 0, 1 and 2 respectively use p, q and a fair choice. -/
def bridgeType (e : ℕ × ℕ) : ℕ :=
  if e = (0,2) then 2 else if e.1 = 0 ∨ e.2 = 2 then 0 else 1

def bridgeProfile (project : ℕ × ℕ → ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  let n (a : ℕ) := (bridgeEdges.filter (fun e => project e == i && bridgeType e == a)).length
  (n 0, n 1, n 2)

/-- On each side exactly one degree-two vertex sees two edges of kind 1. -/
theorem bridge_incidence :
    (List.range 4).map (bridgeProfile Prod.fst) =
      [(2,0,1),(0,2,0),(1,1,0),(1,1,0)] ∧
    (List.range 4).map (bridgeProfile Prod.snd) =
      [(1,1,0),(1,1,0),(2,0,1),(0,2,0)] ∧
    bridgeProfile (fun _ => 0) 0 = (4,4,1) := by decide

/-- Simplify the saving given the two conditional entropy formulas. -/
theorem bridge_saving (h : ℝ → ℝ) (p q : ℝ) (half : h (1/2) = 1) :
    1/2 + 3/2 * ((h (1/2) + 4*h p + 4*h q)/9)
     - 2*((3*h ((2*p+1/2)/3) + 2*h q + 4*h ((p+q)/2))/9)
    = (6 + 6*h p + 2*h q - 6*h ((2*p+1/2)/3) - 8*h ((p+q)/2))/9 := by
  rw [half]
  ring

-- Conditional on the chain rule, the two entropy bounds and one-letter minima.
theorem block_lower {n : ℕ} (w a b c x y r : ℝ) (m i j : Fin n → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c = ∑ t, m t)
    (hi : ∑ t, i t ≤ x) (hj : ∑ t, j t ≤ y)
    (hr : ∀ t, r ≤ w * m t + a * i t + b * j t) :
    n * r ≤ w * c + a * x + b * y := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hr t)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← hc] at h
  linarith [mul_le_mul_of_nonneg_left hi ha, mul_le_mul_of_nonneg_left hj hb]

-- A two-edge partition, after counting the degrees of the four blocks.
theorem two_edge_ratio :
    (1728 / 256 : ℚ)^4 * (8^8 / 9^9)^2 * (20^40 / (24^24 * 16^16)) =
    (3125 / 2916)^8 ∧ (1:ℚ) < (3125 / 2916)^8 := by norm_num

-- Scalar bound after splitting the self-adjoint form on the two input supports.
theorem support_split (g a b s d z l m : ℝ) (h : 2*g ≤ l-m)
    (hs : s+d = 3) (hu : l ≤ a*s+z) (hl : -b*d ≤ m) :
    2*g ≤ 3*b + (a-b)*s + z := by
  linarith [congrArg (fun t : ℝ => b*t) hs]

-- Vanishing of h' C h in the integer direction construction.
theorem centered_pair (x y v w : ℤ) :
    let r := x^2 + y^2
    let u := v*x^2 + w*y^2
    x^2*(r^2*v-u*x^2) - 2*x*y*(u*x*y) + y^2*(r^2*w-u*y^2) = 0 := by
  dsimp
  ring

/-- Center a symmetric two-by-two integer core with a possibly nonzero
off-diagonal entry. Nondegeneracy of the corrected core is separate. -/
theorem centered_symmetric_pair (x y a b c : ℤ) :
    let m := (x^2 + y^2)^2
    let q := a*x^2 + 2*b*x*y + c*y^2
    x^2*(m*a-q*x^2) + 2*x*y*(m*b-q*x*y) + y^2*(m*c-q*y^2) = 0 := by
  dsimp
  ring

-- At row m, B is the preceding weighted sum, T the new unweighted sum
-- and Z is the unnormalised first moment of the centred index.
theorem causal_increment (m B T Z : ℝ) (hm : 1 < m)
    (hz : Z = 2*B - (m-1)*T) :
    (B+T)^2 / (m*(m+1)/2) - B^2 / (m*(m-1)/2) =
      T^2/m - Z^2/(m*(m^2-1)) := by
  have hm0 : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  rw [hz, show m^2 - 1 = (m-1)*(m+1) by ring]
  field_simp
  ring

-- The analytic bounds at the parameter c are inputs to this implication.
theorem causal_moment (u v g c : ℝ) (hc : c*u = v)
    (h : g^3 * (1-c^2) ≤ (u-c*v)^2) (hp : 0 < 1-c^2) :
    g^3 ≤ u^2-v^2 := by
  apply (mul_le_mul_iff_of_pos_right hp).mp
  rw [← hc] at h ⊢
  convert h using 1
  ring

open Finset in
/-- Sum the supplied prefix bounds through the last row. Equality in the sum
requires a tight last increment. The one-row estimate is an input. -/
theorem causal_telescope (a b : ℕ → ℝ) (n : ℕ) (hz : b 0 = 0)
    (h : ∀ j, j ≤ n → a (j+1) ≤ b (j+1) - b j) :
    (∑ i ∈ range (n+1), a (i+1)) ≤ b (n+1) ∧
    ((∑ i ∈ range (n+1), a (i+1)) = b (n+1) → a (n+1) = b (n+1) - b n) := by
  have hprev : (∑ i ∈ range n, a (i+1)) ≤ b n := by
    calc
      _ ≤ ∑ i ∈ range n, (b (i+1) - b i) := sum_le_sum fun j hj => h j (mem_range.mp hj).le
      _ = b n := by rw [sum_range_sub, hz, sub_zero]
  rw [sum_range_succ]
  constructor
  · linarith [h n le_rfl]
  · intro hh
    linarith [h n le_rfl]

end PLDR.Consequences
