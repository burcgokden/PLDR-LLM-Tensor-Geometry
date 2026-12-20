module
public import Proofs.Gram

@[expose] public section
noncomputable section
namespace PLGAStability
open Matrix Finset Filter Topology
open PLDR
variable {I : Type} [Fintype I] [Nonempty I] {ε m : ℝ}

def margin (ε : ℝ) (x : I → ℝ) := 1 - PLDR.sq (radial ε x) / Fintype.card I

lemma margin_mul (he : 0 < ε) (x : I → ℝ) : margin ε x * denom ε x ^ 2 = ε := by
  have h := denom_pos he x
  rw [margin,radial_sq he,← denom_sq he]
  have e := denom_sq he x
  have hc : (Fintype.card I:ℝ) ≠ 0 := by positivity
  field_simp
  field_simp at e
  linarith

lemma radial_bound (he : 0 < ε) (hm : 0 < m) (x y : I → ℝ)
    (hx : m ≤ margin ε x) (hy : m ≤ margin ε y) :
    m ^ 3 * distSq x y ≤ ε * distSq (radial ε x) (radial ε y) := by
  let a := denom ε x
  let b := denom ε y
  let d := (Fintype.card I : ℝ)
  let D := distSq x y
  let L := distSq (radial ε x) (radial ε y)
  let S := PLDR.sq (fun i => x i + y i)
  have ha : 0 < a := denom_pos he x
  have hb : 0 < b := denom_pos he y
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 ≤ D := PLDR.sq_nonneg _
  have hL : 0 ≤ L := PLDR.sq_nonneg _
  have ex : PLDR.sq x = d * (a^2 - ε) := by
    unfold a; rw [denom_sq he,add_sub_cancel_right]; exact (mul_div_cancel₀ _ hd.ne').symm
  have ey : PLDR.sq y = d * (b^2 - ε) := by
    unfold b; rw [denom_sq he,add_sub_cancel_right]; exact (mul_div_cancel₀ _ hd.ne').symm
  have e : (a*b)^2*L = a*b*D - d*(a-b)^2*(a*b+ε) := by
    have aux : (a*b)^2*L = a*b*D + (b-a)*(b*PLDR.sq x - a*PLDR.sq y) := by
      simp only [L,D,distSq,PLDR.sq,radial,
        mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      change (a*b)^2*(x i/a - y i/b)^2 = _
      field_simp
      ring
    rw [aux,ex,ey]
    ring
  have hs : a*b*S ≤ d*(a+b)^2*(a*b-ε) := by
    have heq : S+D = 2*PLDR.sq x + 2*PLDR.sq y := by
      simp only [S,D,distSq,PLDR.sq,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [ex,ey] at heq
    have h := mul_nonneg (_root_.sq_nonneg (a*b)) hL
    rw [e] at h
    linarith only [h,congrArg (fun z => a*b*z) heq]
  have hc : d*(a-b)^2*(a*b) ≤ (a*b-ε)*D := by
    have ht := sum_mul_sq_le_sq_mul_sq univ (fun i => x i+y i) (fun i => x i-y i)
    have hz : (∑ i, (x i+y i)*(x i-y i)) = d*(a-b)*(a+b) := by
      rw [show d*(a-b)*(a+b) = PLDR.sq x - PLDR.sq y by rw [ex,ey];ring]
      rw [PLDR.sq,PLDR.sq,← sum_sub_distrib]; apply sum_congr rfl; intro i _;ring
    rw [hz] at ht
    change _ ≤ S * D at ht
    have ht' := mul_le_mul_of_nonneg_left ht (mul_pos ha hb).le
    rw [← mul_assoc _ S] at ht'
    apply le_of_mul_le_mul_left _ (show 0 < d*(a+b)^2 by positivity)
    linarith only [ht',mul_le_mul_of_nonneg_right hs hD]
  have hl : ε^2 * D ≤ (a*b)^3 * L := by
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ a*b+ε by positivity),
      congrArg (fun z => a*b*z) e]
  have hm' : m*(a*b) ≤ ε := by
    have x' : m*a^2 ≤ ε := (mul_le_mul_of_nonneg_right hx (_root_.sq_nonneg a)).trans_eq (margin_mul he x)
    have y' : m*b^2 ≤ ε := (mul_le_mul_of_nonneg_right hy (_root_.sq_nonneg b)).trans_eq (margin_mul he y)
    nlinarith [mul_nonneg hm.le (_root_.sq_nonneg (a-b))]
  apply le_of_mul_le_mul_left _ (show 0 < ε^2 by positivity)
  calc
    _ = m^3*(ε^2*D) := by ring
    _ ≤ m^3*((a*b)^3 * L) := by gcongr
    _ = (m*(a*b))^3 * L := by ring
    _ ≤ ε^3 * L := by gcongr
    _ = _ := by change _ = ε^2*(ε*L); ring

end PLGAStability
