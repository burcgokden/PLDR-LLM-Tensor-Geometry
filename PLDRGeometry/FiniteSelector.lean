module

public import PLDRGeometry.OneCopy

@[expose] public section

/-! Products of exact feature recoveries. Each pair of selector indices
is available to input one and the output. Only the second feature maps
are applied at input two. The common token wire is suppressed. -/

noncomputable section
namespace PLDR.Wires.FiniteSelector
open Matrix
open scoped Kronecker

variable {I K J H O P : Type} [Fintype I] [Fintype K]

/-- Group each pair of input features at its own site. -/
def paired (X : Matrix (I × I) O ℝ) (Y : Matrix (K × K) P ℝ) :
    Matrix ((I × K) × (I × K)) (O × P) ℝ :=
  (X ⊗ₖ Y).submatrix (Equiv.prodProdProdComm I K I K) id

/-- The second input uses B ⊗ D independently of the pair of selectors. -/
theorem pair_translates (X : Matrix (I × I) O ℝ) (Y : Matrix (K × K) P ℝ)
    (A : J → Mat I) (C : H → Mat K) (B : Mat I) (D : Mat K) :
    translatedSlices (paired X Y) (fun z : J × H => A z.1 ⊗ₖ C z.2) (B ⊗ₖ D) =
    (translatedSlices X A B ⊗ₖ translatedSlices Y C D).submatrix
      (Equiv.prodProdProdComm I K I K) (Equiv.prodProdProdComm J H O P) := by
  let e := Equiv.prodProdProdComm I K I K
  have shuffle (U : Mat I) (V : Mat K) :
      (U ⊗ₖ V) ⊗ₖ (B ⊗ₖ D) = ((U ⊗ₖ B) ⊗ₖ (V ⊗ₖ D)).submatrix e e := by
    ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨a,c⟩,⟨b,d⟩⟩
    simp only [kronecker_apply, submatrix_apply, e, Equiv.prodProdProdComm_apply]
    ring
  ext ab ⟨⟨j,h⟩,⟨o,p⟩⟩
  change (((A j ⊗ₖ C h) ⊗ₖ (B ⊗ₖ D)) * (X ⊗ₖ Y).submatrix e id) ab (o,p) = _
  rw [shuffle, submatrix_mul_equiv, ← mul_kronecker_mul]
  rfl

variable [Fintype J] [Fintype H] [Fintype O] [Fintype P]
variable [DecidableEq I] [DecidableEq K]

/-- R is the transpose of the local output map. -/
def recovers (X : Matrix (I × I) O ℝ) (J : Type) [Fintype J] : Prop :=
  ∃ (A : J → Mat I) (B : Mat I) (R : Matrix (J × O) (I × I) ℝ),
    translatedSlices X A B * R = 1

theorem pair_recovers {X : Matrix (I × I) O ℝ} {Y : Matrix (K × K) P ℝ}
    (hx : recovers X J) (hy : recovers Y H) : recovers (paired X Y) (J × H) := by
  obtain ⟨A,B,R,hR⟩ := hx
  obtain ⟨C,D,S,hS⟩ := hy
  refine ⟨fun z => A z.1 ⊗ₖ C z.2, B ⊗ₖ D,
    (R ⊗ₖ S).submatrix (Equiv.prodProdProdComm J H O P)
      (Equiv.prodProdProdComm I K I K), ?_⟩
  rw [pair_translates, submatrix_mul_equiv, ← mul_kronecker_mul, hR, hS,
      one_kronecker_one, submatrix_one_equiv]

theorem two_copies [Nontrivial I] (P₀ : Mat I) (hp : P₀ = 1 ∨ P₀ = centering I) :
    let X := blockSlices (polar P₀)
    recovers (paired X X) (Bool × Bool) := by
  obtain ⟨A,L,hL⟩ := OneCopy.two_exist P₀ hp
  rw [uses_one_wire, full_slices] at hL
  have hx : recovers (blockSlices (polar P₀)) Bool := ⟨A, 1, Lᵀ, hL⟩
  exact pair_recovers hx hx

/-- Apply the cut and the repeated one-copy bound as integer hypotheses. -/
theorem width64 {r N m : ℕ} (hr : r = 2080 ∨ r = 2079)
    (hN : 1 ≤ N ∧ N ≤ 4) (cut : 64^(2*N) ≤ m*r^N) (rep : m ≤ 2^N) :
    m = 2^N := by
  obtain ⟨lo,hi⟩ := hN
  rcases hr with h|h <;> subst r <;> interval_cases N <;>
    norm_num at cut rep ⊢ <;> omega

/-- At width 64, a bound on the mass lost by late pivots suffices
for the scalar inequality on the chart dimension. -/
theorem pivot_mass64 (p q i : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hi : 0 ≤ i) (gap : p-q ≤ i/2) :
    (129/130)*(2*p-p^2-i) ≤ 2*q - q^2 - (1/65)*q*(1-q) := by
  rcases le_total p q with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-p-q by linarith),
        _root_.sq_nonneg p]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hp hq),
        _root_.sq_nonneg p]

/-- The centered spread condition for five and six copies, after
clearing the common denominator (2 times 2079) raised to each power. -/
theorem width64_spread :
    2*((64*65:ℕ)^5 - (64*63)^5) ≤ (63*66)^5 ∧
    2*((64*65:ℕ)^6 - (64*63)^6) ≤ (63*66)^6 := by
  norm_num

/-- With the larger rank, one fewer selector fails the output cut.
With the smaller rank, the pivot ceiling fits 30 and 59 selectors. -/
theorem width64_endpoints :
    (29*2080^5 < (64:ℕ)^10 ∧ 130*64^10 ≤ 129*30*2079^5) ∧
    (58*2080^6 < (64:ℕ)^12 ∧ 130*64^12 ≤ 129*59*2079^6) := by
  norm_num

/-- The two integer conclusions require the output cut and the finite
upper bound. The chart and projection argument is separate. -/
theorem width64_choice {r N m : ℕ} (hr : r = 2080 ∨ r = 2079)
    (hN : N = 5 ∨ N = 6) (cut : 64^(2*N) ≤ m*r^N)
    (up : m ≤ (130*64^(2*N) + 129*r^N - 1)/(129*r^N)) :
    m = (if N = 5 then 30 else 59) := by
  rcases hr with h|h <;> subst r <;> rcases hN with h|h <;> subst N <;>
    norm_num at cut up ⊢ <;> omega

/-- Slack after a common upper bound on the integral is supplied.
The Boolean selects the lower-density branch. The arguments encode
100 p, 1000 z and the integer upper bound in millionths. -/
def certificateSlack (lo : Bool) (x t v : ℚ) : ℚ :=
  let p := x/100
  let q := if lo then p else (201*p-1)/200
  let lam : ℚ := if lo then 1/20 else 1/65
  3/4*(2*q-q^2-lam*q*(1-q))+t/1000*p-v/1000000-1249/1250*(2*p-p^2/2)

/-- Both endpoint comparisons on each interval, with both branches at 1/2.
This checks rational arithmetic only, independently of the corner laws. -/
theorem certificate_endpoints :
    certificateSlack true 0 610 0 = 0 ∧
    0 < certificateSlack true 30 610 0 ∧
    0 < certificateSlack true 30 706 24129 ∧
    0 < certificateSlack true 50 706 24129 ∧
    0 < certificateSlack false 50 815 90200 ∧
    0 < certificateSlack false 80 815 90200 ∧
    0 < certificateSlack false 80 913 169073 ∧
    0 < certificateSlack false 90 913 169073 ∧
    0 < certificateSlack false 90 946 198702 ∧
    0 < certificateSlack false 93 946 198702 ∧
    0 < certificateSlack false 93 961 212672 ∧
    0 < certificateSlack false 96 961 212672 ∧
    0 < certificateSlack false 96 978 228864 ∧
    0 < certificateSlack false 100 978 228864 := by
  norm_num [certificateSlack]

/-- Seven matching pairs of ceilings, the two different ordinary ceilings
at ten copies, and a uniform bound for the mass of a centered word. -/
theorem extra_ceilings :
    (114*2080^7 < (64:ℕ)^14 ∧ 1250*64^14 ≤ 1249*115*2080^7) ∧
    (226*2080^8 < (64:ℕ)^16 ∧ 1250*64^16 ≤ 1249*227*2080^8) ∧
    (445*2080^9 < (64:ℕ)^18 ∧ 1250*64^18 ≤ 1249*446*2080^9) ∧
    (115*2079^7 < (64:ℕ)^14 ∧ 1250*64^14 ≤ 1249*116*2079^7) ∧
    (227*2079^8 < (64:ℕ)^16 ∧ 1250*64^16 ≤ 1249*228*2079^8) ∧
    (447*2079^9 < (64:ℕ)^18 ∧ 1250*64^18 ≤ 1249*448*2079^9) ∧
    (881*2079^10 < (64:ℕ)^20 ∧ 1250*64^20 ≤ 1249*882*2079^10) ∧
    (876*2080^10 < (64:ℕ)^20 ∧ 64^20 ≤ 877*2080^10 ∧
      1249*877*2080^10 < 1250*64^20 ∧ 1250*64^20 ≤ 1249*878*2080^10) ∧
    200*2080^10 ≤ 201*(2079:ℕ)^10 := by norm_num

/-- The finite conclusions assume the output cut and the upper bound
with constant 1249/1250. For the stronger ordinary ten-copy bound
see ordinary_ten below. -/
theorem width64_extension {r N m : ℕ} (hr : r = 2080 ∨ r = 2079)
    (hN : 7 ≤ N ∧ N ≤ 10) (cut : 64^(2*N) ≤ m*r^N)
    (up : m ≤ (1250*64^(2*N) + 1249*r^N - 1)/(1249*r^N)) :
    if r = 2080 then
      if N = 7 then m = 115 else if N = 8 then m = 227 else
      if N = 9 then m = 446 else 877 ≤ m ∧ m ≤ 878
    else m = (if N = 7 then 116 else if N = 8 then 228 else
      if N = 9 then 448 else 882) := by
  obtain ⟨lo, hi⟩ := hN
  rcases hr with h|h <;> subst r <;> interval_cases N <;>
    norm_num at cut up ⊢ <;> omega

/-- Slack for the ordinary four-coordinate certificate. The three
arguments give 100 p, 10^5 z and an upper bound for 10^8 B(z). -/
def ordinarySlack (x t u : ℚ) : ℚ :=
  let p := x/100
  3/5*(2*p-p^2-p*(1-p)/65) + t/100000*p - u/100000000 -
    39997/40000*(2*p-p^2/2)

/-- Rational tests at both endpoints of each interval. The integral
bounds in the last argument are independent numerical hypotheses. -/
theorem ordinary_endpoints :
    ordinarySlack 0 83000 0 = 0 ∧
    0 < ordinarySlack 20 83000 0 ∧
    0 < ordinarySlack 20 87265 804557 ∧
    0 < ordinarySlack 50 87265 804557 ∧
    0 < ordinarySlack 50 92713 3626899 ∧
    0 < ordinarySlack 80 92713 3626899 ∧
    0 < ordinarySlack 80 96799 6874664 ∧
    0 < ordinarySlack 95 96799 6874664 ∧
    0 < ordinarySlack 95 98434 8453449 ∧
    0 < ordinarySlack 98 98434 8453449 ∧
    0 < ordinarySlack 98 98797 8809684 ∧
    0 < ordinarySlack 99 98797 8809684 ∧
    0 < ordinarySlack 99 98979 8989131 ∧
    0 < ordinarySlack 100 98979 8989131 := by
  norm_num [ordinarySlack]

/-- At ten copies 876 fails the cut and 877 meets the sufficient bound. -/
theorem ordinary_cut :
    876*(2080:ℕ)^10 < 4096^10 ∧ 40000*(4096:ℕ)^10 ≤ 39997*877*2080^10 := by
  norm_num

/-- Deduce the integer minimum from the output cut and the upper bound
with constant 39997/40000. The spanning argument supplies the latter. -/
theorem ordinary_ten {m : ℕ} (cut : 4096^10 ≤ m*2080^10)
    (up : m ≤ (40000*4096^10 + 39997*2080^10 - 1)/(39997*2080^10)) : m = 877 := by
  norm_num at cut up
  omega

end PLDR.Wires.FiniteSelector
