module
public import Proofs.Gain

@[expose] public section
noncomputable section
namespace PLGAStability
open Matrix Finset Filter Topology
open PLDR
variable {I : Type} [Fintype I] [Nonempty I] {ε m : ℝ}

/-- In the original coordinates, p is √d times the centered Schur vector.
The kernel equation is D(1-p)=0. -/
def Witness (D : I → I → ℝ) (p : I → ℝ) (τ : ℝ) :=
  ∑ i, p i = 0 ∧ PLDR.sq p ≤ Fintype.card I * τ^2 ∧
  ∀ i, ∑ j, D i j * (1 - p j) = 0

def energy (D : I → I → ℝ) := ∑ i, PLDR.sq (D i)
def centered (D : I → I → ℝ) := fun i => center (D i)
def symm (D : I → I → ℝ) := ∀ i j, D i j = D j i

omit [Nonempty I] in
lemma energy_nn (D : I → I → ℝ) : 0 ≤ energy D := sum_nonneg fun _ _ => PLDR.sq_nonneg _

lemma split_row (x : I → ℝ) :
    PLDR.sq x = PLDR.sq (center x) + Fintype.card I * (mean x)^2 := by
  have he : ∑ i, (x i)^2 = ∑ i, ((center x i)^2 + 2*mean x*center x i + (mean x)^2) := by
    apply sum_congr rfl
    intro i _
    unfold center
    ring
  simp only [sum_add_distrib,← mul_sum,sum_center,mul_zero,add_zero,sum_const,
    card_univ,nsmul_eq_mul] at he
  exact he

lemma off_axis (D : I → I → ℝ) (h : symm D) :
    energy D ≤ 2 * energy (centered D) + (∑ i, mean (D i))^2 := by
  let d := (Fintype.card I:ℝ)
  let r i := mean (D i)
  have hd : 0 < d := by unfold d; positivity
  have he (j : I) : d*center r j = ∑ i, centered D i j := by
    have hf : d * r j = ∑ i, D i j := by
      unfold r mean
      rw [mul_div_cancel₀ _ hd.ne']
      exact sum_congr rfl fun i _ => h j i
    change d*(r j-((∑ i, r i)/d)) = ∑ i, (D i j - r i)
    rw [mul_sub,hf,mul_div_cancel₀ _ hd.ne',sum_sub_distrib]
  have hk (j : I) : d*(center r j)^2 ≤ ∑ i, (centered D i j)^2 := by
    have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => centered D i j)
    simp only [one_mul,← he,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
    apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc,← pow_two,← mul_pow];exact ht
  have hc : d*PLDR.sq (center r) ≤ energy (centered D) := by
    rw [PLDR.sq,mul_sum]
    exact (sum_le_sum (fun j _ => hk j)).trans_eq sum_comm
  have hr : energy D = energy (centered D) + d*PLDR.sq r := by
    unfold energy centered
    rw [show PLDR.sq r = ∑ i, (r i)^2 from rfl,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => split_row _
  have hm : d * mean r = ∑ i, mean (D i) := mul_div_cancel₀ _ hd.ne'
  rw [hr,split_row r,← hm]
  change _ + d * (_ + d * _) ≤ _
  linarith

omit [Nonempty I] in
lemma weighted (D E : I → I → ℝ) (p q : I → ℝ) (τ : ℝ)
    (hd : symm D) (he : symm E) (hp : Witness D p τ) (hq : Witness E q τ) :
    ∑ i, ∑ j, (D i j - E i j) =
      ∑ i, ∑ j, (D i j - E i j) * (p j + q j - p i * q j) := by
  have h1 : ∑ i, ∑ j, D i j * (1-p i) * (1-q j) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← sum_mul]
    simp_rw [show ∀ i, D i j = D j i from fun i => hd i j,hp.2.2,zero_mul]
  have h2 : ∑ i, ∑ j, E i j * (1-p i) * (1-q j) = 0 := by
    apply sum_eq_zero
    intro i _
    simp_rw [mul_right_comm (E i _) (1-p i)]
    rw [← sum_mul,hq.2.2,zero_mul]
  have h3 : ∑ i, ∑ j, (D i j-E i j)*p i = ∑ i, ∑ j, (D i j-E i j)*p j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hd j i,he j i]
  have hx : ∑ i, ∑ j, (D i j-E i j)*(p j+q j-p i*q j) =
      ∑ i, ∑ j, ((D i j-E i j) - D i j*(1-p i)*(1-q j) + E i j*(1-p i)*(1-q j)
        - (D i j-E i j)*p i + (D i j-E i j)*p j) := by
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hx]
  simp only [sum_add_distrib,sum_sub_distrib,h1,h2,sub_zero,add_zero]
  linarith

omit [Nonempty I] in
lemma weight_energy (D E : I → I → ℝ) (p q : I → ℝ) (τ : ℝ)
    (hp : Witness D p τ) (hq : Witness E q τ) :
    energy (fun i j => p j + q j - p i*q j) ≤
      (Fintype.card I:ℝ)^2 * (4*τ^2 + τ^4) := by
  let d : ℝ := Fintype.card I
  have h (j : I) : (∑ i, (p j+q j-p i*q j)^2) ≤
      d*(2*(p j)^2+2*(q j)^2) + PLDR.sq p * (q j)^2 := by
    have he : (∑ i, (p j+q j-p i*q j)^2) =
        ∑ i, ((p j+q j)^2 - p i*(2*q j*(p j+q j)) + (p i)^2 * (q j)^2) :=
      sum_congr rfl fun _ _ => by ring
    rw [he,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← sum_mul,← sum_mul,hp.1,zero_mul,sub_zero]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (show (p j+q j)^2 ≤ 2*p j^2+2*q j^2 by nlinarith [_root_.sq_nonneg (p j-q j)])
      (show 0 ≤ d by unfold d; positivity)) _
  unfold energy PLDR.sq
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  change d*(2*PLDR.sq p + 2*PLDR.sq q) + PLDR.sq p * PLDR.sq q ≤ d^2*_
  have hd : 0 ≤ d := by unfold d; positivity
  have ha : PLDR.sq p ≤ d*τ^2 := hp.2.1
  have hb : PLDR.sq q ≤ d*τ^2 := hq.2.1
  have := PLDR.sq_nonneg q
  calc
    _ ≤ d*(2*(d*τ^2)+2*(d*τ^2)) + (d*τ^2)*(d*τ^2) := by gcongr
    _ = _ := by ring

theorem completion {D E : I → I → ℝ} {p q : I → ℝ} {τ : ℝ}
    (hd : symm D) (he : symm E) (hp : Witness D p τ) (hq : Witness E q τ) :
    energy (D-E) ≤ (2 + 4*τ^2 + τ^4) * energy (centered (D-E)) := by
  let A := D-E
  let W (i j : I) := p j + q j - p i * q j
  let d : ℝ := Fintype.card I
  have hd0 : 0 < d := by unfold d; positivity
  have hw (i : I) : ∑ j, W i j = 0 := by
    simp [W,sum_sub_distrib,sum_add_distrib,← mul_sum,hp.1,hq.1]
  have ha : d * ∑ i, mean (A i) = ∑ i, ∑ j, centered A i j * W i j := by
    have hx : d * ∑ i, mean (A i) = ∑ i, ∑ j, (D i j-E i j) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => mul_div_cancel₀ _ hd0.ne'
    rw [hx,weighted D E p q τ hd he hp hq]
    apply sum_congr rfl
    intro i _
    simp only [centered,center,sub_mul (A i _),sum_sub_distrib,← mul_sum,hw,mul_zero,sub_zero]
    rfl
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun a : I × I => centered A a.1 a.2)
    (fun a : I × I => W a.1 a.2)
  simp only [Fintype.sum_prod_type,← ha,mul_pow] at ht
  have hs : (∑ i, mean (A i))^2 ≤ (4*τ^2+τ^4)*energy (centered A) := by
    apply le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
    change _ ≤ energy (centered A) * energy W at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left (weight_energy _ _ _ _ _ hp hq)
      (energy_nn _)).trans_eq ?_)
    unfold d; ring
  have h := off_axis A (fun i j => by simp [A,hd i j,he i j])
  change energy A ≤ _ * energy (centered A)
  linarith

end PLGAStability
