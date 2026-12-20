module

public import SliceCore.Windows

/-! The unrestricted integer statement and the arithmetic, finite-field and
characteristic-zero reductions used in Appendix C. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Research

/-- Width is d+2. One may take T to be Fin N → Fin s. The second conjunct
requires the integral identity on the extracted basis with the second input
unchanged. The first allows arbitrary integer matrices on both inputs. -/
def FullC1 : Prop :=
  ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ (c : Bool) (m : ℕ)
    (T : Type) [Fintype T] [DecidableEq T] [Nonempty T],
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m)

/-- The order of quantification inside PrimeCover is essential. A different
integer coefficient family for each prime is insufficient. -/
def Outstanding : Prop :=
  ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ c : Bool,
    (c = true ∨ (d+2)%2 = 0) → ceiling d c N < 2^N → ¬fits d N c →
    ¬(d = 1 ∧ c = true ∧ 2 ≤ ceiling 1 true N ∧
      3^N ≤ (Three.advance^[N] (ceiling 1 true N,false)).1) →
    ¬(d = 2 ∧ c = true ∧ (N = 3 ∨ N = 5)) →
    ¬(d = 4 ∧ c = false ∧ N = 2) →
    PrimeCover d c N (ceiling d c N)

theorem full_iff_outstanding : FullC1 ↔ Outstanding := by
  constructor
  · intro h d N hd hn c _ _ _ _ _ _
    exact prime_iff.mpr (rings_iff.mp ((h d N hd hn c _ Unit).2.mpr le_rfl))
  intro h d N hd hn c m T _ _ _
  have exactAt : Realizes d c N (ceiling d c N) := by
    by_cases h₀ : 2^N ≤ ceiling d c N
    · exact (repeated_cover d N c).pad h₀
    by_cases hf : fits d N c
    · exact (exact_of_fits hd hf).mpr le_rfl
    by_cases h₃ : d = 1 ∧ c = true ∧ 2 ≤ ceiling 1 true N ∧
        3^N ≤ (Three.advance^[N] (ceiling 1 true N,false)).1
    · rcases h₃ with ⟨rfl,rfl,hm,he⟩
      exact Three.output hm he
    by_cases h₄ : d = 2 ∧ c = true ∧ (N = 3 ∨ N = 5)
    · rcases h₄ with ⟨rfl,rfl,he⟩
      exact centered_four N he
    by_cases h₆ : d = 4 ∧ c = false ∧ N = 2
    · rcases h₆ with ⟨rfl,rfl,rfl⟩
      exact Six.square
    by_cases hp : c = true ∨ (d+2)%2 = 0
    · exact prime_iff.mp (h d N hd hn c hp (by omega) hf h₃ h₄ h₆)
    have hc : c = false := by cases c <;> simp_all
    subst c
    exact (odd_exact d ((d+2)/2) N _ (by omega)).mpr le_rfl
  have e : Realizes d c N m ↔ ceiling d c N ≤ m :=
    ⟨necessary,exactAt.pad⟩
  exact ⟨⟨site_lower, fun h₁ => (e.mpr h₁).sites T⟩,rings_iff.trans e⟩

/-- These show only that our arithmetic construction misses the threshold.
They are not counterexamples to the theorem in the preprint. -/
theorem centered_four_power_four :
    ceiling 2 true 4 = 10 ∧ (boost 2 true)^[4] 10 = 244 ∧ ¬fits 2 4 true := by
  decide +kernel

theorem centered_three_power_twelve :
    ceiling 1 true 12 = 1157 ∧ (Three.advance^[12] (1157,false)).1 = 531365 ∧
    (Three.advance^[12] (1157,false)).1 < 3^12 ∧ ¬fits 1 12 true := by
  decide +kernel

/-- The remaining arithmetic cases, using a finite set of primes for each
proposed coefficient family. The bound on width follows from repetition. -/
def MissingCertificates : Prop :=
  ∀ d N : ℕ, 1 ≤ d → 4 ≤ N → d+2 < N*2^N → ∀ c : Bool,
    ¬exactRange d c N →
    ∃ A : Fin (ceiling d c N) → (Fin N → Index d) → (Fin N → Index d) → ℤ,
      minorTest (system (words (block d c) N) A)

theorem full_iff_finite_certificates : FullC1 ↔ MissingCertificates := by
  constructor
  · intro h d N hd hn _ c _
    exact (test_iff _ _ _ _).mpr ((h d N hd (by omega) c _ Unit).2.mpr le_rfl)
  intro h d N hd _ c m T _ _ _
  apply Realizes.threshold
  by_cases a : exactRange d c N
  · exact covered_exact hd a
  have hn : 4 ≤ N := by
    by_contra! e
    exact a (Or.inl (by omega))
  have hw : d+2 < N*2^N := by
    by_contra! e
    exact a (Or.inr (Or.inl (wide d N c e)))
  exact rings_iff.mp ((test_iff _ _ _ _).mp (h d N hd hn hw c a))

/-- A sufficient alternative. Once a pencil with the required nonzero
determinants is fixed, local choices may be made independently at the
finitely many specified primes. This does not assert that such pencils exist. -/
def RemainingPencils : Prop :=
  ∀ d N : ℕ, 1 ≤ d → 4 ≤ N → d+2 < N*2^N → ∀ c : Bool,
    ¬exactRange d c N → Pencil.AtCeiling d c N

theorem finite_of_pencils (h : RemainingPencils) : MissingCertificates := by
  intro d N hd hn hw c e
  apply (test_iff _ _ _ _).mpr
  exact (Pencil.threshold (m:=ceiling d c N) (h d N hd hn hw c e) Unit).2.mpr le_rfl

/-- Arithmetic gaps in the combined sufficient range. -/
theorem remaining_examples :
    ¬exactRange 2 true 4 ∧ ¬exactRange 1 true 12 ∧
    ¬exactRange 6 false 4 := by
  refine ⟨?_,?_,?_⟩
  all_goals unfold exactRange transferFits
  all_goals decide +kernel


/-- Domains outside the two integral construction tests, the finite
window, and repetition. The square sieve covers this range. -/
def Tail : Prop :=
  ∀ (d N : ℕ), 1 ≤ d → 12 ≤ N → (64 < d+2 ∨ 256 < N) → d+2 < N*2^N →
    ∀ c : Bool, ¬exactRange d c N → ¬Incidence.blockRange d c N →
      Realizes d c N (ceiling d c N)

theorem full_iff_four_and_tail : FullC1 ↔ Realizes 2 true 4 10 ∧ Tail := by
  constructor
  · intro h
    have get (d N : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ N) (c : Bool) :
        Realizes d c N (ceiling d c N) :=
      rings_iff.mp ((h d N hd hn c _ Unit).2.mpr le_rfl)
    exact ⟨get 2 4 (by decide) (by decide) true,
      fun d N hd hn _ _ c _ _ => get d N hd (by omega) c⟩
  rintro ⟨four,tail⟩ d N hd _ c m T _ _ _
  apply Realizes.threshold
  by_cases h : d=2 ∧ c=true ∧ N=4
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact four
  by_cases w : Incidence.window d N
  · exact Incidence.in_window hd w h
  by_cases a : exactRange d c N
  · exact covered_exact hd a
  by_cases b : Incidence.blockRange d c N
  · exact Incidence.of_blocks hd b
  have u : d+2 < N*2^N := by
    by_contra! k
    exact a (.inr (.inl (wide d N c k)))
  unfold Incidence.window at w
  exact tail d N hd (by omega) (by omega) u c a b

theorem centered_three_twelve : Realizes 1 true 12 1157 := by
  exact Incidence.in_window (by decide : 1 ≤ 1) (.inl ⟨by decide,by decide⟩)
    (by decide : ¬ (1=2 ∧ true=true ∧ 12=4))

theorem ordinary_eight_four : Realizes 6 false 4 10 := Incidence.eight_four

open RestrictedImage

/-- The obstruction at exact divisibility never occurs in positive degree. -/
theorem strict_capacity {d N : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ N) (c : Bool) :
    (d+2)^N * (d+2)^N < ceiling d c N * count d c ^ N := by
  have h := count_twice d c
  have hu : (d+2)*(d+2) < 2 * count d c := by
    cases c <;> simp at h <;> nlinarith
  have hl : count d c < (d+2)*(d+2) := by
    cases c <;> simp at h <;> nlinarith
  apply lt_of_le_of_ne ((ceiling_le d N _ c).mp le_rfl)
  intro he
  rw [← mul_pow] at he
  have hdiv : count d c ^ N ∣ ((d+2)*(d+2))^N := he ▸ dvd_mul_left _ _
  obtain ⟨k,hk⟩ := (Nat.pow_dvd_pow_iff (by omega : N ≠ 0)).mp hdiv
  have h₂ : 2 ≤ k := by
    by_contra! hb
    have : count d c * k ≤ count d c * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  nlinarith [Nat.mul_le_mul_left (count d c) h₂]

/-- The Nth root of the ratio of c to αβ in the square argument,
where the paper writes c for the dimension ratio. -/
def eta (c : Bool) (w : ℝ) :=
  (2*w/(w+1)) * ((w*(w+1)-2*(if c then 1 else 0))/(w*(w+1)+2*(if c then 1 else 0)))

theorem ratio_small {w : ℝ} (hw : 3 ≤ w) (c : Bool) :
    15/14 ≤ eta c w ∧ 3/10 ≤ weight c w := by
  have hu : 0 < w := by linarith
  have hl : 0 < w*(w+1)-2 := by nlinarith
  have h : (3:ℝ)/2 ≤ 2*w/(w+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · have ht : (5:ℝ)/7 ≤
        (w*(w+1)-2*(if c then 1 else 0))/(w*(w+1)+2*(if c then 1 else 0)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      cases c <;> norm_num <;> nlinarith
    exact le_trans (by norm_num : (15:ℝ)/14 ≤ (3/2)*(5/7))
      (mul_le_mul h ht (by norm_num) (by positivity))
  · unfold weight
    apply (le_div_iff₀ (by cases c <;> norm_num <;> nlinarith)).mpr
    cases c <;> norm_num <;> nlinarith

theorem ratio_large {w : ℝ} (hw : 64 ≤ w) (c : Bool) :
    19/10 ≤ eta c w ∧ 19/20 ≤ weight c w := by
  have hu : 0 < w := by linarith
  have hl : 0 < w*(w+1)-2 := by nlinarith
  have h : (39:ℝ)/20 ≤ 2*w/(w+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · have ht : (38:ℝ)/39 ≤
        (w*(w+1)-2*(if c then 1 else 0))/(w*(w+1)+2*(if c then 1 else 0)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      cases c <;> norm_num <;> nlinarith
    exact le_trans (by norm_num : (19:ℝ)/10 ≤ (39/20)*(38/39))
      (mul_le_mul h ht (by norm_num) (by positivity))
  · unfold weight
    apply (le_div_iff₀ (by cases c <;> norm_num <;> nlinarith)).mpr
    cases c <;> norm_num <;> nlinarith

theorem square_size {w : ℝ} {N : ℕ} (hw : 3 ≤ w) (hn : 12 ≤ N)
    (h : 64 ≤ w ∨ 180 ≤ N) (c : Bool) : 1512 ≤ eta c w ^ N * weight c w ^ 4 := by
  rcases h with h|h
  · obtain ⟨he,ht⟩ := ratio_large h c
    have hp : 0 ≤ eta c w := by linarith
    have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 19/10) hn
    exact le_trans (by norm_num : (1512:ℝ) ≤ (19/10)^12 * (19/20)^4)
      (mul_le_mul (hm.trans (pow_le_pow_left₀ (by norm_num) he N))
        (pow_le_pow_left₀ (by norm_num) ht 4) (by positivity) (by positivity))
  obtain ⟨he,ht⟩ := ratio_small hw c
  have hp : 0 ≤ eta c w := by linarith
  have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 15/14) h
  exact le_trans (by norm_num : (1512:ℝ) ≤ (15/14)^180 * (3/10)^4)
    (mul_le_mul (hm.trans (pow_le_pow_left₀ (by norm_num) he N))
      (pow_le_pow_left₀ (by norm_num) ht 4) (by positivity) (by positivity))

/-- The remaining square existence lemma, with the size hypothesis in
ratio form. This definition does not assert the lemma. -/
def SquareCriterion : Prop :=
  ∀ d N : ℕ, 1 ≤ d → 12 ≤ N → ∀ c : Bool,
    1512 ≤ eta c (d+2:ℕ) ^ N * weight c (d+2:ℕ) ^ 4 →
    Realizes d c N (ceiling d c N)

theorem tail_of_square (h : SquareCriterion) : Tail := by
  intro d N hd hn hw _ c _ _
  apply h d N hd hn c
  apply square_size (by exact_mod_cast (by omega : 3 ≤ d+2)) hn
  rcases hw with a|a
  · left
    exact_mod_cast (by omega : 64 ≤ d+2)
  · right
    omega

theorem full_iff_four_and_square :
    FullC1 ↔ Realizes 2 true 4 10 ∧ SquareCriterion := by
  constructor
  · intro h
    refine ⟨(full_iff_four_and_tail.mp h).1, ?_⟩
    intro d N hd hn c _
    exact rings_iff.mp ((h d N hd (by omega) c _ Unit).2.mpr le_rfl)
  exact fun ⟨h,k⟩ => full_iff_four_and_tail.mpr ⟨h,tail_of_square k⟩

/-- The dimension hypothesis can be stated directly with the slice
counts, as in the square criterion. -/
theorem ratio_identity {d : ℕ} (hd : 1 ≤ d) (c : Bool) :
    let w : ℝ := (d+2:ℕ)
    let r : ℝ := count d c
    let a : ℝ := count d false
    eta c w * (a/r) * (2*a/r-1) = w^2/r := by
  intro w r a
  have eq (b : Bool) : 2*(count d b:ℝ) = w*(w+1) - 2*(if b then 1 else 0) := by
    have e := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (IntegralSlices.count_twice d b)
    unfold w
    cases b <;> norm_num at e ⊢ <;> linarith
  have hr : 0 < r := by unfold r; exact_mod_cast positive d c
  have ha : 0 < a := by unfold a; exact_mod_cast positive d false
  have hw : 3 ≤ w := by unfold w; exact_mod_cast (by omega : 3 ≤ d+2)
  have hw1 : 0 < w+1 := by linarith
  have he : 2*a = w*(w+1) := by simpa [a] using eq false
  have hg : 2*r = w*(w+1) - 2*(if c then 1 else 0) := eq c
  have ht : w*(w+1)+2*(if c then 1 else 0) = 2*(2*a-r) := by linarith
  have hp : 0 < 2*a-r := by cases c <;> simp at hg <;> linarith
  unfold eta
  rw [← hg,ht,show 2*a/r-1 = (2*a-r)/r by field_simp]
  field_simp
  nlinarith

theorem size_in_counts {d N : ℕ} (hd : 1 ≤ d) (c : Bool)
    (h : 1512 ≤ eta c (d+2:ℕ) ^ N * weight c (d+2:ℕ) ^ 4) :
    let w : ℝ := (d+2:ℕ)
    let r : ℝ := count d c
    let a : ℝ := count d false
    1512 * (a/r)^N * (2*a/r-1)^N ≤ (w^2/r)^N * weight c w ^ 4 := by
  intro w r a
  have h₁ : r ≤ a := by
    unfold r a
    exact_mod_cast (show count d c ≤ count d false by unfold count; simp)
  have hr : 0 < r := by unfold r; exact_mod_cast positive d c
  have ha : 0 < a := by unfold a; exact_mod_cast positive d false
  have hb : 0 ≤ 2*a/r-1 := sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by linarith))
  have he : eta c w * (a/r) * (2*a/r-1) = w^2/r := ratio_identity hd c
  rw [← he, mul_pow,mul_pow]
  change 1512 ≤ eta c w ^ N * weight c w ^ 4 at h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (show 0 ≤ (a/r)^N by positivity)) (show 0 ≤ (2*a/r-1)^N by positivity)).trans_eq (by ring)

theorem sample_length {τ B : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) (hb : 1 ≤ B) :
    let L : ℝ := (⌈1 + 12*B / τ^2⌉₊ : ℕ)
    12*B ≤ (L-1)*τ^2 ∧ L*τ^2 ≤ 14*B := by
  intro L
  have e : 1 + 12*B/τ^2 ≤ L := Nat.le_ceil _
  have f : L < 1 + 12*B/τ^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : 0 < τ^2 := by positivity
  have g := (lt_div_iff₀ hpow).mp (show L - 2 < 12*B/τ^2 by linarith)
  exact ⟨(div_le_iff₀ hpow).mp (by linarith),by nlinarith⟩

/-- Two normalized rank regimes of the square count.  Here θ is
the test rank divided by n, b the joint image rank divided by n and
D the normalized cost of recording the tuple. -/
def margin (τ θ b H D : ℝ) :=
  (1-θ)^2-H+(1-τ/8)*θ*b-D

theorem high_rank {τ θ x b H D : ℝ}
    (ht : 0 ≤ τ) (h : τ/3 ≤ θ) (hb : 0 ≤ b) (ha : b ≤ 1-θ)
    (hk : H ≤ psi τ b + τ^2*(b-x)/6) (hd : D ≤ τ^2*x/6) :
    τ^2*b/8 ≤ margin τ θ b H D := by
  have hg : 0 ≤ (1-θ-b)*(1-θ+τ*b) :=
    mul_nonneg (by linarith) (by linarith [mul_nonneg ht hb])
  have hh : 0 ≤ τ*b*(θ-τ/3) := mul_nonneg (by positivity) (by linarith)
  unfold margin
  unfold psi at hk
  linarith only [hh,hg,hk,hd]

theorem low_rank {τ θ b H D : ℝ}
    (ht : 0 ≤ τ) (hu : τ ≤ 1) (hp : 0 ≤ θ) (h : θ ≤ τ/3)
    (hb : (1-τ^2/12)*H ≤ b) (hk : H ≤ psi τ (1-θ))
    (hd : D ≤ τ^2*(1-H)/18) :
    θ*τ/8 ≤ margin τ θ b H D := by
  let g := (1-τ/8)*θ
  let u := psi τ (1-θ)
  have h₁ : 0 ≤ g := mul_nonneg (by linarith) hp
  have h₂ : g ≤ θ := by dsimp [g]; nlinarith
  have h₃ : 0 ≤ 1 - g*(1-τ^2/12) - τ^2/18 := by
    nlinarith [mul_nonneg h₁ (sq_nonneg τ)]
  have hc := mul_nonneg h₃ (sub_nonneg.mpr (show H ≤ u from hk))
  have ha : 2/3 ≤ 1-θ := by linarith
  have hu₁ : u ≤ 1 := by unfold u psi; nlinarith [mul_nonneg (mul_nonneg ht hp) (by linarith : 0 ≤ 1-θ)]
  have hu₂ : 1-u ≤ 2*θ := by
    unfold u psi
    nlinarith [mul_nonneg ht (sq_nonneg θ)]
  have he : (1-θ)^2-u+θ*u = τ*θ*(1-θ)^2 := by unfold u psi; ring
  have hg : 0 ≤ θ-g*(1-τ^2/12) := by nlinarith [mul_nonneg h₁ (sq_nonneg τ)]
  have hg' : θ-g*(1-τ^2/12) ≤ θ*(τ/8+τ^2/12) := by
    unfold g
    linarith [show 0 ≤ θ*τ^3 by positivity]
  have hy : τ/8 ≤ τ*(1-θ)^2-τ/8-τ^2/12-τ^2/9 := by
    have := mul_le_mul_of_nonneg_left (show (4:ℝ)/9 ≤ (1-θ)^2 by nlinarith) ht
    nlinarith
  change _ ≤ (1-θ)^2-H+g*b-D
  linarith only [he, hc, hd, hg', mul_le_mul_of_nonneg_left hy hp,
    mul_le_mul_of_nonneg_left hb h₁, mul_le_mul_of_nonneg_left hu₁ hg,
    mul_le_mul_of_nonneg_left hu₂ (sq_nonneg τ)]

theorem joint_margin {τ θ x b H D n : ℝ}
    (ht : 0 ≤ τ) (hu : τ ≤ 1) (hn : 0 ≤ n) (hp : 0 ≤ θ) (hθ : 1 ≤ n*θ)
    (hb : 0 ≤ b) (hw : 1 ≤ n*b) (ha : b ≤ 1-θ)
    (h₁ : H ≤ psi τ (1-θ)) (h₂ : H ≤ (1+τ^2/12)*b)
    (h₃ : H ≤ psi τ b + τ^2*(b-x)/6)
    (hd : D ≤ min (τ^2*x/6) (τ^2*(1-H)/18)) :
    τ^2*n/8 ≤ n^2*margin τ θ b H D := by
  rcases le_total (τ/3) θ with h|h
  · have hm := high_rank ht h hb ha h₃ (le_min_iff.mp hd).1
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg n),
      mul_le_mul_of_nonneg_left hw (show 0 ≤ τ^2*n by positivity)]
  have hx : (1-τ^2/12)*H ≤ b := by
    have hh : 0 ≤ 1-τ^2/12 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h₂ hh,show 0 ≤ τ^4*b by positivity]
  have hm := low_rank ht hu hp h hx h₁ (le_min_iff.mp hd).2
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg n),
    mul_le_mul_of_nonneg_left hθ (show 0 ≤ τ*n by positivity),
    mul_le_mul_of_nonneg_left (show τ^2 ≤ τ by nlinarith) hn]

/-- Numerical implication from the cost of recording the largest slices
to the two complementary rank estimates. The number of sampled slices is
6L. The variables A, B are the factors called α and β in Appendix C. -/
theorem cost_bound {τ A B C L H x D : ℝ}
    (hp : 0 < τ) (ha : 1 ≤ A) (hc : 0 < C)
    (hh : H ≤ 1) (hx : 0 ≤ x)
    (size : 1512*A*B ≤ C*τ^4) (hl : L*τ^2 ≤ 14*B)
    (hD : D = (6*L/C)*min (3*A*x) (1-H)) (hL : 0 ≤ L) :
    D ≤ min (τ^2*x/6) (τ^2*(1-H)/18) := by
  have he : 108*L*A ≤ C*τ^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < τ^2 by positivity)
    linarith only [size,mul_le_mul_of_nonneg_right hl (show 0 ≤ A by linarith)]
  rw [hD]
  have pos : 0 ≤ 6*L/C := by positivity
  refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) pos).trans ?_)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) pos).trans ?_)
  · apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
    linarith only [mul_le_mul_of_nonneg_right he hx]
  · apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
    have he' : 108*L ≤ C*τ^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr hh)]

theorem square_margin {τ θ x b H D n z L A B C : ℝ}
    (ht : 0 < τ) (hu : τ ≤ 1) (hn : 0 ≤ n) (hp : 0 ≤ θ) (hθ : 1 ≤ n*θ)
    (hb : 0 ≤ b) (hw : 1 ≤ n*b) (ha : b ≤ 1-θ) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hL : 0 ≤ L) (hA : 1 ≤ A) (hC : 0 < C)
    (htest : 1512*A*B ≤ C*τ^4) (hl : L*τ^2 ≤ 14*B) (hl' : 12*B ≤ (L-1)*τ^2)
    (hxz : x+(L-1)*z ≤ b) (hlz : L*z ≤ b)
    (h₁ : H ≤ psi τ (1-θ)) (h₂ : H ≤ b+B*z) (h₃ : H ≤ psi τ b + 2*B*z)
    (hD : D = (6*L/C)*min (3*A*x) (1-H)) :
    τ^2*n/8 ≤ n^2*margin τ θ b H D := by
  have hh : H ≤ 1 := by
    refine h₁.trans ?_
    have h := psi_mono ht.le hu (by linarith : 0 ≤ 1-θ) (by linarith : 1-θ ≤ 1)
    simpa [psi] using h
  have h₄ := mul_le_mul_of_nonneg_right hl' hz
  apply joint_margin ht.le hu hn hp hθ hb hw ha h₁ _ _
    (cost_bound ht hA hC hh hx htest hl hD hL)
  · linarith only [h₂,h₄,mul_le_mul_of_nonneg_right hlz (sq_nonneg τ),
      mul_nonneg (sq_nonneg τ) hz]
  · linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hxz (sq_nonneg τ)]

namespace Square
open Incidence Module Submodule Rectangular Finset Matrix Pencil
variable {K : Type} [Field K] {d n q l : ℕ} {c : Bool}

/-- One scalar equation is absent from a projectively normalized test. -/
def Normalized (Z : Test K d n q) : Prop :=
  ∃ (i : Word d n) (j : Fin q), Z (Pi.single i 1) j = 1

theorem normalize (Z : Test K d n q) (hz : Z ≠ 0) :
    ∃ t : K, Normalized (t • Z) := by
  classical
  have h : ∃ (i : Word d n) (j : Fin q), Z (Pi.single i 1) j ≠ 0 := by
    by_contra! e
    apply hz
    apply LinearMap.ext
    intro u
    funext j
    change Z u j = 0
    rw [← (Pi.basisFun K (Word d n)).sum_repr u, map_sum, Finset.sum_apply]
    simp [e]
  obtain ⟨i,j,hij⟩ := h
  exact ⟨(Z (Pi.single i 1) j)⁻¹,i,j,by simp [hij]⟩

def Described [CharZero K] (c : Bool) (l : ℕ) (Z : Test K d n q) : Prop :=
  ∃ S : Finset K, S.card + 2 ≤ l*finrank K (LinearMap.range (push c Z)) ∧
      ∀ E : IntermediateField ℚ K, (∀ x ∈ S, x ∈ E) →
      ∀ u : Word d n → K, (∀ i, u i ∈ E) → ∀ j, Z u j ∈ E

theorem injective_rank (Z : Test K d n q) (hz : LinearMap.ker (push c Z) = ⊥) :
    finrank K (LinearMap.range (push c Z)) = count d c ^ n := by
  have e := (push c Z).finrank_range_add_finrank_ker
  rw [hz,finrank_bot, add_zero, Module.finrank_pi] at e
  simpa only [Box,Fintype.card_fun,slots,Fintype.card_fin,count] using e

theorem zero_kernel [CharZero K] (hd : 1 ≤ d) (hn : 1 ≤ n)
    (Z : Test K d n ((d+2)^n)) (h : Normalized Z) (hz : LinearMap.ker (push c Z) = ⊥) :
    Described c (ceiling d c n) Z := by
  classical
  obtain ⟨i,j,he⟩ := h
  let I := Word d n × Fin ((d+2)^n)
  let S := (univ : Finset I).erase (i,j)
  let f := fun u : I => Z (Pi.single u.1 1) u.2
  refine ⟨S.image f, ?_,fun E hs u hu k => ?_⟩
  · rw [injective_rank _ hz]
    have hw := strict_capacity hd hn c
    have hh : S.card + 1 = (d+2)^n * (d+2)^n := by
      simp only [S,card_erase_add_one (mem_univ _),card_univ,I,Fintype.card_prod,Word,Index,
        Fintype.card_fun,Fintype.card_fin]
    have hk : (S.image f).card ≤ S.card := card_image_le
    omega
  have hcol (a : Word d n) : Z (Pi.single a 1) k ∈ E := by
    by_cases h : (a,k) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [he]; exact E.one_mem
    exact hs _ (mem_image.mpr ⟨(a,k),mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩)
  rw [← (Pi.basisFun K (Word d n)).sum_repr u, map_sum, Finset.sum_apply]
  apply E.sum_mem
  intro a _
  rw [map_smul]
  simpa using E.mul_mem (hu a) (hcol a)

/-- Only normalized tests that kill a nonzero box slice require
further parameter estimates in characteristic zero. -/
def PositiveIncidence [CharZero K] (d n : ℕ) (c : Bool) : Prop :=
  ∀ Z : Test K d n ((d+2)^n), Normalized Z → LinearMap.ker (push c Z) ≠ ⊥ →
    Described c (ceiling d c n) Z

set_option maxHeartbeats 1400000 in
theorem exclude_line [CharZero K] (c : Bool)
    {a : Axis d n q l → K} (ha : AlgebraicIndependent ℚ a)
    (b : Fin l → Fin q → Word d n → ℤ) (s : K)
    (Z : Test K d n q) (desc : Described c l Z)
    (h : ∀ i, (push c Z).dualMap (coords (move a b s) i) = 0) : False := by
  classical
  let r := finrank K (LinearMap.range (push c Z))
  obtain ⟨S,hs,hS⟩ := desc
  let E := IntermediateField.adjoin ℚ (↑(insert s S) : Set K)
  have he : ∀ x ∈ S, x ∈ E := fun _ hx =>
    IntermediateField.subset_adjoin _ _ (mem_insert_of_mem hx)
  let x := fun i u j => move a b s i j u
  have eq (i) (v : Box d c n → K) :
      ∑ u, ∑ j, x i u j * push c Z v u j = 0 := LinearMap.congr_fun (h i) v
  choose T hc hT using fun i => constrained E c Z (hS E he) (x i) (eq i)
  let U := insert s S ∪ univ.biUnion T
  let D := IntermediateField.adjoin ℚ (U : Set K)
  have hu : ∀ v ∈ U, v ∈ D := fun _ hv => IntermediateField.subset_adjoin _ _ hv
  have le : E ≤ D := IntermediateField.adjoin_le_iff.mpr
    (fun v hv => hu v (mem_union_left _ hv))
  have hv (i j u) : a (i,j,u) ∈ D := by
    have e : x i u j ∈ D := hT i D le
      (fun v h => hu v (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))) _ _
    have es : s ∈ D := hu _ (mem_union_left _ (mem_insert_self _ _))
    have := D.sub_mem e (D.mul_mem es (D.intCast_mem (b i j u)))
    simpa [x,move] using this
  have lb := generators ha U (by rintro ⟨i,j,u⟩; exact hv i j u)
  have ub := (card_union_le (insert s S) (univ.biUnion T)).trans
    (Nat.add_le_add (card_insert_le s S) (card_biUnion_le))
  have e : (∑ i, (T i).card) + l*r ≤ l*(Fintype.card (Word d n)*q) := by
    have g := sum_le_sum (s:=univ) (fun i _ => hc i)
    simpa [sum_add_distrib,r] using g
  have w : Fintype.card (Word d n) = (d+2)^n := by simp [Word,Index]
  simp only [Axis,Fintype.card_prod,Fintype.card_fin,w] at lb
  rw [w,Nat.mul_comm ((d+2)^n) q] at e
  unfold U at lb
  change S.card + 2 ≤ l*r at hs
  omega

theorem onto_generic [CharZero K] (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hyp : PositiveIncidence (K:=K) d n c)
    {a : Axis d n ((d+2)^n) (ceiling d c n) → K} (ha : AlgebraicIndependent ℚ a)
    (b : Fin (ceiling d c n) → Fin ((d+2)^n) → Word d n → ℤ) (s : K) :
    onto c (move a b s) := by
  have good : ¬fails (push c) (ceiling d c n) (coords (move a b s)) := by
    rintro ⟨Z,hz,h⟩
    obtain ⟨t,ht⟩ := normalize Z hz
    have e : Described c (ceiling d c n) (t • Z) := by
      by_cases hk : LinearMap.ker (push c (t • Z)) = ⊥
      · exact zero_kernel hd hn _ ht hk
      exact hyp _ ht hk
    apply exclude_line c ha b s _ e
    intro i
    apply LinearMap.ext
    intro v
    have eq : push c (t • Z) v = t • push c Z v := rfl
    change coords (move a b s) i (push c (t • Z) v) = 0
    rw [eq,map_smul]
    have hv : coords (move a b s) i (push c Z v) = 0 := LinearMap.congr_fun (h i) v
    rw [hv,smul_zero]
  intro U
  obtain ⟨v,hv⟩ := reaches (coords _) good U
  exact ⟨v, fun j u => by simpa [coords,Pi.single_apply,ite_apply] using hv j u⟩

section Finite
variable [Fintype K]

abbrev Sample (K : Type) [Field K] (d n q l : ℕ) :=
  Fin l → Dual K (Word d n → Fin q → K)

abbrev Fiber (Z : Test K d n q) (c : Bool) (l : ℕ) :=
  Fin l → LinearMap.ker (push c Z).dualMap

abbrev EmptyTests (K : Type) [Field K] (d n q : ℕ) (c : Bool) :=
  {Z : Test K d n q // LinearMap.ker (push c Z) = ⊥}

abbrev OtherTests (K : Type) [Field K] (d n q : ℕ) (c : Bool) :=
  {Z : Test K d n q // Z ≠ 0 ∧ LinearMap.ker (push c Z) ≠ ⊥}

abbrev EmptyPairs (K : Type) [Field K] (d n q l : ℕ) (c : Bool) :=
  Σ Z : EmptyTests K d n q c, Fiber Z.val c l
abbrev OtherPairs (K : Type) [Field K] (d n q l : ℕ) (c : Bool) :=
  Σ Z : OtherTests K d n q c, Fiber Z.val c l

theorem fiber_size {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y]
    [Module K Y] [FiniteDimensional K Y] (l b : ℕ) (g : X →ₗ[K] Y) (h : b ≤ l * finrank K (LinearMap.range g)) :
    Nat.card (Fin l → LinearMap.ker g.dualMap) * (Fintype.card K) ^ b ≤
      Nat.card (Fin l → Dual K Y) := by
  have he := g.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at he
  rw [Nat.card_fun, Nat.card_fun, Module.natCard_eq_pow_finrank (K:=K) (V:=LinearMap.ker g.dualMap),
    Module.natCard_eq_pow_finrank (K:=K) (V:=Dual K Y), Nat.card_eq_fintype_card (α:=K),
    Nat.card_eq_fintype_card (α:=Fin l), Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  rw [← he,add_mul]
  exact (Nat.add_le_add_left h _).trans_eq (by ring)

/-- Even at the prime 2, tests that kill no nonzero slice use at
most half of the total budget for pairs of tests and samples. -/
theorem zero_count (hd : 1 ≤ d) (hn : 1 ≤ n) (c : Bool) :
    let m := ceiling d c n
    let u := (d+2)^n
    Nat.card (EmptyPairs K d n u m c)*2 ≤ Nat.card (Sample K d n u m) := by
  classical
  intro m u
  let p := Fintype.card K
  have hp : 0 < p := Fintype.card_pos
  have := Module.finite_of_finite K (M:=Test K d n u)
  have := Module.finite_of_finite K (M:=Dual K (Word d n → Fin u → K))
  let E := EmptyTests K d n u c
  let _ := Fintype.ofFinite E
  have he : Nat.card E ≤ p^(u*u) := by
    have h := Nat.card_le_card_of_injective (fun z : E => z.val) Subtype.val_injective
    rw [Module.natCard_eq_pow_finrank (K:=K) (V:=Test K d n u)] at h
    simpa only [Test, Module.finrank_linearMap, Module.finrank_pi,
      Fintype.card_fin,Word,Index,Fintype.card_fun,Nat.card_eq_fintype_card,p,u] using h
  apply le_of_mul_le_mul_left _ (show 0 < p^(u*u) by positivity)
  rw [← mul_assoc, mul_comm (p^(u*u)), mul_assoc]
  calc
    _ ≤ Nat.card (EmptyPairs K d n u m c)*p^(u*u+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Fintype.one_lt_card)
    _ ≤ Nat.card E * Nat.card (Sample K d n u m) := by
      unfold EmptyPairs
      rw [Nat.card_sigma, sum_mul]
      calc
        _ ≤ ∑ _ : E, Nat.card (Sample K d n u m) := by
          apply sum_le_sum
          intro Z _
          apply fiber_size m _ (push c Z.val)
          rw [injective_rank Z.val Z.property]
          exact strict_capacity hd hn c
        _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ he

def PositiveCount (K : Type) [Field K] (d n : ℕ) (c : Bool) : Prop :=
  let m := ceiling d c n
  let u := (d+2)^n
  Nat.card (OtherPairs K d n u m c)*2 < Nat.card (Sample K d n u m)

theorem no_failure (hd : 1 ≤ d) (hn : 1 ≤ n) (hh : PositiveCount K d n c) :
    ∃ A : Fin (ceiling d c n) → Fin ((d+2)^n) → Word d n → K, onto c A := by
  classical
  let m := ceiling d c n
  let u := (d+2)^n
  have := Module.finite_of_finite K (M:=Test K d n u)
  have := Module.finite_of_finite K (M:=Dual K (Word d n → Fin u → K))
  let S := Sample K d n u m
  let B := EmptyPairs K d n u m c
  let F := OtherPairs K d n u m c
  let proj : B ⊕ F → S :=
    Sum.elim (fun b i => (b.2 i).val) (fun f i => (f.2 i).val)
  have ok : ∃ a : S, ¬fails (push c) m a := by
    by_contra! bad
    have sur : Function.Surjective proj := by
      intro a
      obtain ⟨Z,hz,h⟩ := bad a
      by_cases hk : LinearMap.ker (push c Z) = ⊥
      · exact ⟨Sum.inl ⟨⟨Z,hk⟩, fun i => ⟨a i,h i⟩⟩,rfl⟩
      exact ⟨Sum.inr ⟨⟨Z,hz,hk⟩, fun i => ⟨a i,h i⟩⟩,rfl⟩
    have hle := Nat.card_le_card_of_surjective proj sur
    rw [Nat.card_sum] at hle
    have he : Nat.card B * 2 ≤ Nat.card S := zero_count hd hn c
    change Nat.card F * 2 < Nat.card S at hh
    omega
  obtain ⟨a,ha⟩ := ok
  refine ⟨fun i j x => a i (Pi.single x (Pi.single j 1)),fun T => ?_⟩
  exact reaches a ha T

/-- A small integral exponent avoids logarithms in the final count. -/
theorem exponent_budget {u p : ℕ} (hu : 3^12 ≤ u) (hp : 2 ≤ p) :
    16*u^5 < p^(u/100) := by
  have large (k : ℕ) (hk : 128 ≤ k) : 16*(100*(k+1))^5 < 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have e := Nat.pow_le_pow_left
        (show 10 * (100 * (k + 1 + 1)) ≤ 11 * (100 * (k + 1)) by omega) 5
      rw [mul_pow, mul_pow 11] at e
      rw [pow_succ 2 k]
      norm_num at e
      omega
  have h : 128 ≤ u/100 := by norm_num at hu; omega
  have e : u ≤ 100*(u/100+1) := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left e 5))
    ((large _ h).trans_le (Nat.pow_le_pow_left hp _))

theorem exponent_minimum {u : ℕ} {τ : ℝ} (ht : 3/10 ≤ τ) :
    ((u/100:ℕ):ℝ) ≤ τ^2*u/8 := by
  have a : ((u/100:ℕ):ℝ)*100 ≤ u := by exact_mod_cast Nat.div_mul_le_self u 100
  have b : (8:ℝ)/100 ≤ τ^2 := by nlinarith
  linarith only [a,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg u)]

/-- The stratum index may combine test rank, kernel dimension, largest
slice rank and largest joint rank. Every value is positive in this part
of the count. -/
def Strata (K : Type) [Field K] [Fintype K] (d n : ℕ) (c : Bool) : Prop :=
  let m := ceiling d c n
  let u := (d+2)^n
  let P := OtherPairs K d n u m c
  ∃ code : OtherTests K d n u c → Fin (u^3*count d c^n),
    ∀ i, Nat.card {a : P // code a.1 = i} * Fintype.card K^(u/100) ≤
      8 * Nat.card (Sample K d n u m)

theorem count_of_strata (hd : 1 ≤ d) (hn : 12 ≤ n) (h : Strata K d n c) :
    PositiveCount K d n c := by
  classical
  let m := ceiling d c n
  let u := (d+2)^n
  let P := OtherPairs K d n u m c
  let S := Sample K d n u m
  let r := count d c^n
  let p := Fintype.card K
  have := Module.finite_of_finite K (M:=Test K d n u)
  have := Module.finite_of_finite K (M:=Dual K (Word d n → Fin u → K))
  have hu : 3^12 ≤ u :=
    (Nat.pow_le_pow_left (show 3 ≤ d+2 by omega) 12).trans
      (Nat.pow_le_pow_right (by omega) hn)
  have hr : r ≤ u^2 := by
    have h₂ : count d c ≤ (d+2)^2 := by
      have t := IntegralSlices.count_twice d c
      cases c <;> simp at t <;> nlinarith
    unfold r u
    rw [← pow_mul, Nat.mul_comm n, pow_mul]
    exact Nat.pow_le_pow_left h₂ n
  obtain ⟨code,he⟩ := h
  let f : P → Fin (u^3*r) := fun a => code a.1
  have hsum : Nat.card P * p^(u/100) ≤ (u^3*r)*(8*Nat.card S) := by
    have e := (Equiv.sigmaFiberEquiv f).symm
    rw [Nat.card_congr e, Nat.card_sigma, sum_mul]
    exact (sum_le_sum (s:=univ) (fun i _ => he i)).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul])
  have hs : 0 < Nat.card S := Nat.card_pos
  change Nat.card P * 2 < Nat.card S
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ p^(u/100) by omega)
  calc
    _ = Nat.card P * p^(u/100) * 2 := by ring
    _ ≤ (u^3*r)*(8*Nat.card S)*2 := Nat.mul_le_mul_right 2 hsum
    _ ≤ (u^3*u^2)*(8*Nat.card S)*2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
    _ = Nat.card S * (16*u^5) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (exponent_budget hu Fintype.one_lt_card) hs

end Finite

/-- Positive-kernel estimates over prime fields and generic lines over
an algebraically closed field suffice for the integral square system. -/
theorem assemble (hd : 1 ≤ d) (hn : 1 ≤ n)
    (finite : ∀ p : ℕ, p.Prime → ∀ [Fact p.Prime], PositiveCount (ZMod p) d n c)
    (generic : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L],
      PositiveIncidence (K:=L) d n c) :
    Realizes d c n (ceiling d c n) := by
  classical
  let q := (d+2)^n
  let l := ceiling d c n
  have local_ok (p : ℕ) (hp : p.Prime) : ∃ A : Fin l → Fin q → Word d n → ℤ,
      good p (system (words (block d c) n) A) := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨A,h⟩ := no_failure hd hn (finite p hp)
    let a : Fin l → Fin q → Word d n → ℤ := fun i j x => (A i j x).val
    refine ⟨a,Matrix.mulVec_surjective_iff_exists_right_inverse.mp ?_⟩
    intro T
    obtain ⟨b,hb⟩ := h (Function.curry T)
    refine ⟨Function.uncurry b,?_⟩
    funext ⟨j,x⟩
    rw [← show _ = T (j,x) from hb j x]
    simp only [reduce, system, Matrix.mulVec, dotProduct, of_apply, Fintype.sum_prod_type,
      Function.uncurry, Matrix.map_apply, Int.coe_castRingHom, a, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, expand, LinearMap.coe_mk, AddHom.coe_mk,
      sum_mul, mul_sum, mul_assoc]
    exact sum_congr rfl fun _ _ => sum_comm
  suffices cert : Certificate (words (block d c) n) (Fin l) (Fin q) from Rect.realize cert.covers le_rfl
  let V := words (block d c) n
  obtain ⟨b,Y,hb⟩ : ∃ (b : Fin l → Fin q → Word d n → ℤ)
      (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ), (system V b * Y).det ≠ 0 := by
    obtain ⟨A,B,hB⟩ := local_ok 2 Nat.prime_two
    let Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ :=
      Matrix.of fun j i => (B j i).val
    have hY : Y.map (Int.castRingHom (ZMod 2)) = B := by ext j i; simp [Y]
    have unit : ((system V A * Y).det : ZMod 2) = 1 := by
      change Int.castRingHom (ZMod 2) (system V A * Y).det = 1
      rw [RingHom.map_det]
      change ((system V A * Y).map (Int.castRingHom (ZMod 2))).det = 1
      unfold reduce at hB
      rw [Matrix.map_mul,hY,hB,Matrix.det_one]
    refine ⟨A,Y,?_⟩
    intro e
    rw [e,Int.cast_zero] at unit
    exact zero_ne_one unit
  obtain ⟨L,field,zero,closed,a,ha⟩ := generic_field (Axis d n q l)
  let A := build V (fun i j u => a (i,j,u))
  let D := (system V b).map (Int.castRingHom L)
  have ontoD : Function.Surjective D.mulVec := direction hb
  have line (s : L) : Function.Surjective (A + s • D).mulVec := by
    have e : A + s • D = build V (move a b s) := by
      ext i j
      simp [A,D,build,system,move,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    rw [e]
    exact onto_build c _ (onto_generic hd hn (generic L) ha b s)
  obtain ⟨k,hk⟩ := chain_full A D ontoD line
  obtain ⟨F,hF⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hk
  let x : Vars (Box d c n) (Word d n) (Fin l) (Fin q) k → L :=
    Sum.elim a (fun u => F u.1 u.2)
  have e : D = build V (fun i j u => (b i j u : L)) := by
    unfold D
    rw [← build_int,build_map]
    rfl
  have hx : poly V b k x ≠ 0 := by
    unfold poly
    dsimp only [x,Sum.elim_inl,Sum.elim_inr]
    rw [← e]
    change (chain A D k * F).det ≠ 0
    rw [hF,det_one]
    exact one_ne_zero
  obtain ⟨u,T,hT⟩ := specialize V b k x hx
  refine ⟨u,b,Y,hb,⟨k,T,hT⟩,fun p hp => ?_⟩
  exact local_ok p (Nat.prime_of_mem_primeFactors hp)

/-- The two estimates used in the square argument. -/
def Estimates : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 12 ≤ n → ∀ c : Bool,
    1512 ≤ eta c (d+2:ℕ) ^ n * weight c (d+2:ℕ) ^ 4 →
      (∀ p : ℕ, p.Prime → ∀ [Fact p.Prime], Strata (ZMod p) d n c) ∧
      (∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L],
        PositiveIncidence (K:=L) d n c)

theorem square_of_estimates (h : Estimates) : SquareCriterion := by
  intro d n hd hn c test
  obtain ⟨f,g⟩ := h d n hd hn c test
  apply assemble hd (by omega) _ g
  intro p hp _
  exact count_of_strata hd hn (f p hp)

theorem full_of_estimates (four : Realizes 2 true 4 10) (h : Estimates) : FullC1 :=
  full_iff_four_and_square.mpr ⟨four,square_of_estimates h⟩

end Square

end IntegralSlices.Research
