module
public import Proofs.PairLaw

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}
open Real IntegralSlices
open scoped Classical
variable {d : ℕ} {c : Bool}

lemma transfer [Fintype E] [Fintype A] (p : E → ℝ) (f : E → A) :
    ∑ i, marginal p f i = ∑ e, p e := by simpa using expect p f (fun _ => 1)

lemma orient_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : Edge d c) :
    0 ≤ orient d c u v e := by
  unfold orient joint
  split_ifs <;> positivity

lemma eq_slot (b : Slot d c) : marginal (uniformLaw d c) pair b = 1 / count d c := by
  obtain ⟨e,rfl⟩ := onto_pair b
  rw [uniformLaw,pair_mass,ite_self]
  ring

lemma uniform_law (d : ℕ) (c : Bool) : law (uniformLaw d c) := by
  have hr : 0 < (count d c : ℝ) := by exact_mod_cast positive d c
  refine ⟨orient_pos (by positivity) (by positivity),?_⟩
  rw [← transfer _ pair]
  simp only [eq_slot,sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Slot d c) = count d c from slots d c]
  field_simp

lemma uniform_output (d : ℕ) (c : Bool) :
    entropy (marginal (uniformLaw d c) pair) = log (count d c) := by
  unfold entropy
  simp_rw [show ∀ i : Slot d c, -log (marginal (uniformLaw d c) pair i) = log (count d c)
    from fun i => by rw [eq_slot,one_div,log_inv,neg_neg]]
  rw [← sum_mul, ((uniform_law d c).proj pair).2,one_mul]

lemma uniform_input (hd : 1 ≤ d) (c : Bool) :
    log (count d c) / 2 < entropy (marginal (uniformLaw d c) fst) := by
  let r : ℝ := count d c
  let D : ℝ := (d:ℝ)+2
  have hr : 0 < r := by unfold r;exact_mod_cast positive d c
  have hD : 3 ≤ D := by unfold D; linarith [(show (1:ℝ) ≤ d by exact_mod_cast hd)]
  have hr2 : (D+1)^2 < 4*r := by
    have h := RestrictedImage.double_count d c
    push_cast at h
    change 2*r = D*(D+1)-2*(if c then 1 else 0) at h
    cases c <;> simp at h <;> nlinarith
  let p := marginal (uniformLaw d c) fst
  have hp : law p := (uniform_law d c).proj fst
  have hb (i) : p i ≤ (D+1)/(2*r) := by
    dsimp only [p,uniformLaw]
    rw [(marginals _ _ _ _ i).1]
    change (∑ j, joint d c (1/(2*r)) (1/(2*r)) i j) ≤ _
    by_cases hi : i=0
    · rw [hi,row_zero]
      unfold D
      cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> field_simp <;> linarith
    · rw [row_pos _ _ _ _ hi]
      unfold D;apply le_of_eq; ring
  have hpos : 0 < D+1 := by linarith
  have hh : 1/( (D+1)/(2*r) ) ^ 2 > r := by
    rw [div_pow,div_div_eq_mul_div,gt_iff_lt,lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hr2 hr]
  have hl := log_lt_log hr hh
  rw [one_div,log_inv,log_pow] at hl
  norm_num at hl
  change log r / 2 < entropy p
  refine lt_of_lt_of_le (show log r / 2 < -log ((D+1)/(2*r)) by linarith) ?_
  calc
    _ = ∑ i, p i * (-log ((D+1)/(2*r))) := by rw [← sum_mul,hp.2,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => by
      rcases (hp.1 i).eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log h (hb i))) h.le

lemma price_uniform (P : Price (1/2) (1/2) (1/2)) (d : ℕ) (c : Bool) :
    entropy (marginal (uniformLaw d c) fst) + log (count d c)/2 ≤ P.H (table d c) := by
  have h := tight_price P (pair_support d c) (tight_pairs d c) (uniform_law d c)
  have he : marginal (uniformLaw d c) snd = marginal (uniformLaw d c) fst :=
    funext fun i => (marginals _ _ _ _ i).2.trans (marginals _ _ _ _ i).1.symm
  rw [he,uniform_output] at h
  linarith

end PLGAPrice
