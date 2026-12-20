module
public import SliceCore.Windows

/-! Arithmetic and generic-line incidence for the square criterion. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.CeilingProof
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

theorem exponent_minimum {u : ℕ} {τ : ℝ} (ht : 3/10 ≤ τ) :
    ((u/100:ℕ):ℝ) ≤ τ^2*u/8 := by
  have a : ((u/100:ℕ):ℝ)*100 ≤ u := by exact_mod_cast Nat.div_mul_le_self u 100
  have b : (8:ℝ)/100 ≤ τ^2 := by nlinarith
  linarith only [a,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg u)]

end Square
end IntegralSlices.CeilingProof
