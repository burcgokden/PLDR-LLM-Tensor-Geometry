module
public import Proofs.Amplification

@[expose] public section
noncomputable section
namespace PLGAStability
open Matrix Finset Filter Topology PLDR

/-- Largest eigenvalue in the two component estimate, with the exact zero-radius case. -/
def factor (τ : ℝ) : ℝ :=
  if τ = 0 then 1 else
    (3 + 4*τ^2 + τ^4 + Real.sqrt ((1 + 4*τ^2 - τ^4)^2 + 16*τ^6)) / 2

lemma spectrum {τ : ℝ} (ht : τ ≠ 0) :
    0 < factor τ - (2+4*τ^2) ∧
    (factor τ - (2+4*τ^2)) * (factor τ - (1+τ^4)) = (2*|τ|^3)^2 := by
  let z := 1+4*τ^2-τ^4
  have hs := Real.sq_sqrt (show 0 ≤ z^2+16*τ^6 by positivity)
  unfold factor
  rw [ite_eq_right ht]
  constructor
  · have h : z < Real.sqrt (z^2+16*τ^6) := by
      nlinarith [Real.sqrt_nonneg (z^2+16*τ^6),show 0 < τ^6 by positivity]
    unfold z at h
    linarith
  · rw [mul_pow,← pow_mul, show 3*2 = (2*3:ℕ) from rfl,pow_mul,sq_abs]
    unfold z at hs
    linarith only [hs]

lemma factor_pos (τ : ℝ) : 0 < factor τ := by
  by_cases h : τ = 0
  · simp [factor,h]
  · nlinarith [(spectrum h).1]

theorem factor_lt (τ : ℝ) : factor τ < 2+4*τ^2+τ^4 := by
  by_cases ht : τ = 0
  · norm_num [factor,ht]
  let t := (1+4*τ^2-τ^4)^2+16*τ^6
  have hs := Real.sq_sqrt (show 0 ≤ t by unfold t; positivity)
  have h : Real.sqrt t < 1+4*τ^2+τ^4 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [hs]
    unfold t
    linarith only [show 0 < τ^4 by positivity]
  unfold factor
  rw [ite_eq_right ht]
  unfold t at h
  linarith

lemma component_bound {τ : ℝ} (ht : τ ≠ 0) (x y : ℝ) :
    2*x^2+y^2+(2*|τ| *x+τ^2*y)^2 ≤ factor τ*(x^2+y^2) := by
  obtain ⟨ha,hb⟩ := spectrum ht
  apply le_of_mul_le_mul_left _ ha
  have he : (2*|τ| *x+τ^2*y)^2 = 4*τ^2*x^2+τ^4*y^2+2*(2*|τ|^3)*x*y := by
    rw [show |τ|^3 = |τ| * τ^2 by rw [pow_succ, sq_abs]; ring]
    linear_combination 4*x^2 * sq_abs τ
  rw [he]
  nlinarith only [congrArg (fun t => t*y^2) hb,
    _root_.sq_nonneg ((factor τ-(2+4*τ^2))*x-(2*|τ|^3)*y)]

variable {I : Type} [Fintype I] [Nonempty I]

lemma split_columns (A : I → I → ℝ) (h : symm A) :
    let d : ℝ := Fintype.card I
    let r i := mean (A i)
    let v := center r
    let K := fun i j => centered A i j - v j
    (∀ j, (∑ i, centered A i j) = d*v j) ∧
    energy (centered A) = d*PLDR.sq v + energy K ∧
    energy A = energy (centered A) + d*PLDR.sq v + (∑ i, r i)^2 := by
  intro d r v K
  have hd : 0 < d := by unfold d; positivity
  have he (j : I) : (∑ i, centered A i j) = d*v j := by
    have hf : d * r j = ∑ i, A i j := by
      unfold r mean
      rw [mul_div_cancel₀ _ hd.ne']
      exact sum_congr rfl fun i _ => h j i
    change (∑ i, (A i j - r i)) = d*(r j-((∑ i, r i)/d))
    rw [mul_sub,hf,mul_div_cancel₀ _ hd.ne',sum_sub_distrib]
  refine ⟨he,?_,?_⟩
  · unfold energy PLDR.sq
    rw [sum_comm,mul_sum,sum_comm (f:=fun i j => (K i j)^2),← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hm : mean (fun i => centered A i j) = v j := by
      unfold mean
      rw [he, mul_div_cancel_left₀ _ hd.ne']
    rw [add_comm]
    have hx := split_row (fun i => centered A i j)
    unfold center at hx
    rw [hm] at hx
    exact hx
  · have hr : energy A = energy (centered A) + d*PLDR.sq r := by
      unfold energy centered
      rw [show PLDR.sq r = ∑ i, (r i)^2 from rfl,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => split_row _
    have hm : d * mean r = ∑ i, r i := mul_div_cancel₀ _ hd.ne'
    rw [hr,split_row r,← hm]
    unfold v d
    ring


omit [Nonempty I] in
lemma scalar_part (v p q : I → ℝ) (K : I → I → ℝ) {d τ : ℝ} (hd : 0 < d)
    (hp : PLDR.sq p ≤ d*τ^2) (hq : PLDR.sq q ≤ d*τ^2) :
    |d*(∑ j, v j*(p j+q j)) - ∑ i, ∑ j, K i j*(p i*q j)| ≤
      d * (2*|τ| * Real.sqrt (d*PLDR.sq v) + τ^2*Real.sqrt (energy K)) := by
  have hv := PLDR.sq_nonneg v
  have hk := energy_nn K
  have hb : (∑ j, (p j+q j)^2) ≤ 4*d*τ^2 := by
    calc
      _ ≤ ∑ j, (2*(p j)^2 + 2*(q j)^2) := by
        apply sum_le_sum
        intro j _
        nlinarith [_root_.sq_nonneg (p j-q j)]
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        unfold PLDR.sq at hp hq
        linarith
  have hx : |∑ j, v j*(p j+q j)| ≤ 2*|τ| * Real.sqrt (d*PLDR.sq v) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,sq_abs,Real.sq_sqrt (by positivity)]
    exact (sum_mul_sq_le_sq_mul_sq univ v (fun j => p j+q j)).trans
      ((mul_le_mul_of_nonneg_left hb hv).trans_eq (by ring))
  have hy : |∑ i, ∑ j, K i j*(p i*q j)| ≤ d*(τ^2*Real.sqrt (energy K)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hk]
    have ht := sum_mul_sq_le_sq_mul_sq univ (fun a : I × I => K a.1 a.2)
      (fun a : I × I => p a.1*q a.2)
    simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul] at ht
    refine ht.trans ?_
    change energy K * (PLDR.sq p * PLDR.sq q) ≤ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hp hq (PLDR.sq_nonneg _) (by positivity)) hk).trans_eq
      (by ring)
  rw [mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ hy)
  rw [abs_mul,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left hx hd.le

theorem optimal_completion {D E : I → I → ℝ} {p q : I → ℝ} {τ : ℝ}
    (hd : symm D) (he : symm E) (hp : Witness D p τ) (hq : Witness E q τ) :
    energy (D-E) ≤ factor τ * energy (centered (D-E)) := by
  by_cases ht : τ = 0
  · have hz (B : I → I → ℝ) (w : I → ℝ) (h : Witness B w τ) (i : I) : mean (B i) = 0 := by
      have hw (j : I) : w j = 0 := by
        have h1 : (w j)^2 ≤ PLDR.sq w :=
          single_le_sum (f:=fun k => (w k)^2) (fun _ _ => by positivity) (mem_univ j)
        have h2 := h1.trans h.2.1
        rw [ht] at h2
        nlinarith
      simp only [mean,show (∑ j, B i j) = 0 by simpa [hw] using h.2.2 i,zero_div]
    have hc : centered (D-E) = D-E := by
      funext i j
      have h : mean ((D-E) i) = mean (D i) - mean (E i) := by
        simp [mean,sum_sub_distrib,sub_div]
      simp only [centered,center,h,hz _ _ hp,hz _ _ hq,sub_zero]
    simp [factor,ht,hc]
  let A := D-E
  let W (i j : I) := p j + q j - p i * q j
  let d : ℝ := Fintype.card I
  let r i := mean (A i)
  let v := center r
  let K i j := centered A i j - v j
  have hd0 : 0 < d := by unfold d; positivity
  have hw (i : I) : ∑ j, W i j = 0 := by
    simp [W,sum_sub_distrib,sum_add_distrib,← mul_sum,hp.1,hq.1]
  have ha : d * ∑ i, r i = ∑ i, ∑ j, centered A i j * W i j := by
    have hx : d * ∑ i, r i = ∑ i, ∑ j, (D i j-E i j) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => mul_div_cancel₀ _ hd0.ne'
    rw [hx,weighted D E p q τ hd he hp hq]
    apply sum_congr rfl
    intro i _
    simp only [centered,center,sub_mul (A i _),sum_sub_distrib,← mul_sum,hw,mul_zero,sub_zero]
    rfl
  obtain ⟨hc,hk,hn⟩ := split_columns A (fun i j => by simp [A,hd i j,he i j])
  have heq : d * ∑ i, r i = d*(∑ j, v j*(p j+q j)) - ∑ i, ∑ j, K i j*(p i*q j) := by
    rw [ha,sum_comm,mul_sum,sum_comm (f:=fun i j => K i j*(p i*q j)),← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have h1 : (∑ i, centered A i j * W i j) =
        ∑ i, (centered A i j*(p j+q j) - K i j*(p i*q j) - p i*(v j*q j)) :=
      sum_congr rfl fun _ _ => by unfold W K; ring
    rw [h1,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hp.1,hc,zero_mul,sub_zero,mul_assoc]
  have hs := scalar_part v p q K hd0 hp.2.1 hq.2.1
  rw [← heq,abs_mul,abs_of_pos hd0] at hs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (le_of_mul_le_mul_left hs hd0) 2
  rw [sq_abs] at hsq
  have hl := component_bound ht (Real.sqrt (d*PLDR.sq v)) (Real.sqrt (energy K))
  rw [Real.sq_sqrt (mul_nonneg hd0.le (PLDR.sq_nonneg v)), Real.sq_sqrt (energy_nn K)] at hl
  change energy A ≤ _ * energy (centered A)
  change energy (centered A) = d*PLDR.sq v + energy K at hk
  change energy A = energy (centered A) + d*PLDR.sq v + (∑ i, r i)^2 at hn
  rw [hn,hk]
  linarith only [hsq,hl]


lemma admissible {a t τ : ℝ} (ha : 0 ≤ a) (hb : a ≤ |τ|) (ht : 1 ≤ t) :
    Witness (D a t) ![a/t,-(a/t)] τ := by
  have ht0 : 0 < t := by linarith
  have hl : a/t ≤ |τ| := (div_le_self ha ht).trans hb
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [sq_abs] at hs
  refine ⟨by simp [Fin.sum_univ_two], ?_, ?_⟩
  · simp [PLDR.sq,Fin.sum_univ_two]
    linarith
  · intro i
    simp [D,PLDR.gram,Fin.sum_univ_two,family]
    field_simp
    ring

lemma gaps (u a t : ℝ) :
    energy (D u 1 - D a t) = 4*((u^2-a^2)^2+2*(u-a*t)^2+(1-t^2)^2) ∧
    energy (centered (D u 1 - D a t)) = 4*((u-a*t)^2+(1-t^2)^2) := by
  constructor <;> simp [energy,centered,center,mean,PLDR.sq,D,PLDR.gram,Fin.sum_univ_two,family] <;> ring

/-- Any uniform squared completion constant, even on rank-one Grams of width two,
dominates the Rayleigh quotient in every strictly positive direction. -/
lemma directional {τ B : ℝ} (ht : τ ≠ 0)
    (bound : ∀ (a t : ℝ) (p q : Fin 2 → ℝ), Witness (D |τ| 1) p τ → Witness (D a t) q τ →
      energy (D |τ| 1 - D a t) ≤ B * energy (centered (D |τ| 1 - D a t)))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2*x^2+y^2+(2*|τ| *x+τ^2*y)^2 ≤ B*(x^2+y^2) := by
  let u := |τ|
  have hu : 0 < u := abs_pos.mpr ht
  let z := x+u*y/2
  have hz : 0 < z := by unfold z; positivity
  let f (h : ℝ) := 2*u*z-h*z^2
  let g (h : ℝ) := x+h*z*y/2
  let k (h : ℝ) := y+h*y^2/4
  let P (h : ℝ) := B*((g h)^2+(k h)^2)-((f h)^2+2*(g h)^2+(k h)^2)
  have hc : Continuous P := by unfold P f g k; fun_prop
  have hl : 0 ≤ P 0 := by
    apply ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < u/z by positivity))] with h hp hq
    have h0 : 0 < h := hp
    have hr : h*z < u := (lt_div_iff₀ hz).mp hq
    let a := u-h*z
    let t := 1+h*y/2
    have h1 : 0 ≤ a := sub_nonneg.mpr hr.le
    have h2 : a ≤ |τ| := sub_le_self u (by positivity)
    have h3 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
    have he := bound a t _ _ (admissible hu.le le_rfl le_rfl) (admissible h1 h2 h3)
    rw [(gaps u a t).1,(gaps u a t).2,
      show u^2-a^2 = h*f h by unfold a f; ring,
      show u-a*t = h*g h by unfold a t g z; ring,
      show 1-t^2 = -(h*k h) by unfold t k; ring] at he
    apply le_of_mul_le_mul_left _ (show 0 < 4*h^2 by positivity)
    unfold P
    linarith only [he]
  have hu2 : u^2 = τ^2 := sq_abs τ
  have hf : f 0 = 2*|τ| *x+τ^2*y := by
    change _ = 2*u*x+_
    unfold f z
    rw [← hu2]
    ring
  unfold P at hl
  rw [hf,show g 0 = x by simp [g],show k 0 = y by simp [k]] at hl
  linarith

theorem factor_le {τ B : ℝ}
    (bound : ∀ (a t : ℝ) (p q : Fin 2 → ℝ), Witness (D |τ| 1) p τ → Witness (D a t) q τ →
      energy (D |τ| 1 - D a t) ≤ B * energy (centered (D |τ| 1 - D a t))) :
    factor τ ≤ B := by
  by_cases ht : τ = 0
  · subst τ
    have h := bound 0 2 _ _ (admissible (abs_nonneg _) le_rfl le_rfl)
      (admissible le_rfl (abs_nonneg _) (by norm_num))
    rw [(gaps _ _ _).1,(gaps _ _ _).2] at h
    norm_num [factor] at *
    linarith
  obtain ⟨ha,hb⟩ := spectrum ht
  let x := 2*|τ|^3
  let y := factor τ - (2+4*τ^2)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := ha
  have h := directional ht bound hx hy
  apply le_of_mul_le_mul_right _ (show 0 < x^2 + y^2 by positivity)
  refine le_trans (le_of_eq ?_) h
  have he : (2*|τ| *x+τ^2*y)^2 = 4*τ^2*x^2+τ^4*y^2+2*x*x*y := by
    have h3 : x = 2*|τ| *τ^2 := by unfold x; rw [pow_succ, sq_abs]; ring
    rw [h3]
    linear_combination 4*(2*|τ| *τ^2)^2 * sq_abs τ
  rw [he]
  change y * (factor τ - (1+τ^4)) = x^2 at hb
  have h1 : factor τ = y + (2+4*τ^2) := by unfold y; ring
  linarith only [congrArg (fun t => t * y) hb, congrArg (fun t => t*x^2) h1]


variable {ε m : ℝ} {S : Type} [Fintype S] {Q R : Matrix S I ℝ} {τ : ℝ} {γ p q : I → ℝ}

theorem improved (he : 0 < ε) (hm : 0 < m)
    (hp : Witness (PLDR.gram Q) p τ) (hq : Witness (PLDR.gram R) q τ)
    (hd : Margin ε m (PLDR.gram Q)) (hf : Margin ε m (PLDR.gram R))
    (hk : 0 < kappa γ) (β : I → ℝ) :
    frob (PLDR.gram Q - PLDR.gram R) ≤
      Real.sqrt (factor τ) * Real.sqrt ε / (kappa γ * Real.sqrt (m^3)) *
        frob (normalized ε γ β (PLDR.gram Q) - normalized ε γ β (PLDR.gram R)) := by
  have h := optimal_completion (gram_symm Q) (gram_symm R) hp hq
  have hh := obs (γ:=γ) (β:=β) he hm _ _ hd hf
  let C := factor τ
  have hc : 0 < C := factor_pos τ
  unfold frob
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (energy_nn _),mul_pow,div_pow,mul_pow,mul_pow,
    Real.sq_sqrt hc.le,Real.sq_sqrt he.le,Real.sq_sqrt (by positivity),Real.sq_sqrt (energy_nn _),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold C at *
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ kappa γ^2 * m^3 by positivity),
    mul_le_mul_of_nonneg_left hh hc.le]

end PLGAStability
