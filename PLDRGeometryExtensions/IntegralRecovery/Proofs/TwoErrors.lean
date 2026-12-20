module
public import Proofs.Divisible
@[expose] public section
noncomputable section
namespace PLGADistortion
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

lemma minor_det [DecidableEq J] (E : Matrix I I ℝ) (r c : J ↪ I)
    (h : mass E ≤ Fintype.card I) :
    |((1-E).submatrix r c).det| ≤ (2 : ℝ)^Fintype.card I := by
  have ho : mass ((1 : Matrix I I ℝ).submatrix r c) ≤ Fintype.card J := by
    have aux (j : J) : (∑ i, ((1 : Matrix I I ℝ) (r i) (c j))^2) ≤ 1 := by
      rw [← sum_map (f := fun i => ((1 : Matrix I I ℝ) i (c j))^2) _ r]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)) ?_
      simp [Matrix.one_apply,ite_pow]
    simpa [mass] using sum_le_sum (s := univ) fun j _ => aux j
  apply gram_det _ _ _ (Fintype.card_le_of_injective r r.injective)
  refine le_trans (b := 2 * mass ((1 : Matrix I I ℝ).submatrix r c) +
    2 * mass (E.submatrix r c)) ?_ (by gcongr; exact (subset_mass E r c).trans h)
  simp only [mass,submatrix_apply, Matrix.sub_apply,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg ((1 : Matrix I I ℝ) (r i) (c j) + E (r i) (c j))]

lemma mod_two (Z H : Matrix I I ℤ) (a : ℕ) (ha : 0 < a) :
    (Fintype.card I : ℝ) ≤ (castZ Z).rank +
      mass (1 - castZ (Z + (2:ℤ)^a • H)) := by
  classical
  let X := Z + (2:ℤ)^a • H
  let s := univ.filter (fun j : I => ∀ i, X i j = (1 : Matrix I I ℤ) i j)
  have col (j : s) (i : s) : X i j = (1 : Matrix I I ℤ) i j :=
    (mem_filter.mp j.property).2 i
  let D := Z.submatrix (Subtype.val : s → I) (Subtype.val : s → I)
  have hz : (Int.castRingHom (ZMod 2)).mapMatrix D = 1 := by
    ext i j
    have he := congrArg (Int.castRingHom (ZMod 2)) (col j i)
    have h0 : ((2:ℤ)^a : ZMod 2) = 0 := by
      rw [show ((2:ℤ) : ZMod 2) = 0 by decide,zero_pow ha.ne']
    simp only [X,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,
      Int.coe_castRingHom,Int.cast_pow,h0,zero_mul,add_zero] at he
    simpa [D,Matrix.one_apply,Subtype.val_inj] using he
  have hd : D.det ≠ 0 := by
    intro e
    have h1 := RingHom.map_det (Int.castRingHom (ZMod 2)) D
    rw [hz,det_one,e,map_zero] at h1
    exact zero_ne_one h1
  have hr : s.card ≤ (castZ Z).rank := by
    have hreal : (castZ D).det ≠ 0 := by
      change ((Int.castRingHom ℝ).mapMatrix D).det ≠ 0
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr hd
    have he := rank_of_det_ne_zero hreal
    rw [Fintype.card_coe] at he
    rw [← he]
    exact rank_submatrix_le (castZ Z) (Subtype.val : s → I) (Subtype.val : s → I)
  have bad (j : I) (hj : j ∈ sᶜ) : (1:ℝ) ≤ ∑ i, ((1 - castZ X) i j)^2 := by
    have hbad := mem_compl.mp hj
    simp only [s,mem_filter,mem_univ,true_and] at hbad
    push Not at hbad
    obtain ⟨i,hi⟩ := hbad
    refine le_trans ?_ (single_le_sum (f := fun i => ((1 - castZ X) i j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    let z := (1 : Matrix I I ℤ) i j - X i j
    have hv : (1:ℤ) ≤ z^2 := by
      have hne : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      exact Int.add_one_le_of_lt (sq_pos_of_ne_zero hne)
    have e : (1 - castZ X) i j = (z:ℝ) := by simp [z,castZ,Matrix.one_apply]
    rw [e]
    exact_mod_cast hv
  have hm : (↑(sᶜ.card) : ℝ) ≤ mass (1 - castZ X) := by
    calc
      _ = ∑ _i ∈ sᶜ, (1:ℝ) := by simp
      _ ≤ _ := (sum_le_sum bad).trans (sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have e : (Fintype.card I : ℝ) = s.card + (sᶜ.card : ℝ) := by
    exact_mod_cast (card_add_card_compl s).symm
  rw [e]
  exact add_le_add (by exact_mod_cast hr) hm

lemma pow_gap (a b n k r : ℕ) (ha : 0 < a) (h : (a+b)*(k-r) ≤ b*k+n)
    (hk : k ≤ n) (hb : 1 ≤ b) :
    (k:ℝ) ≤ r + (2*b:ℝ)/a*n := by
  have h1 : a*k ≤ a*r + 2*b*n := by
    have t : a*k ≤ a*r+(a+b)*(k-r) := by
      have hh := Nat.mul_le_mul_left a (show k ≤ r+(k-r) by omega)
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right a b)) _)
    nlinarith [Nat.mul_le_mul_left b hk,Nat.mul_le_mul_right n hb]
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < (a:ℝ))]
  have hx : (a:ℝ)*k ≤ a*r+2*b*n := by exact_mod_cast h1
  linarith

lemma minor_count (Z H : Matrix I I ℤ) (a b : ℕ) (E : Matrix I I ℝ)
    (he : castZ (Z + (2:ℤ)^(a+b) • H) = (2:ℝ)^b • (1-E))
    (hm : mass E ≤ Fintype.card I) :
    (a+b)*((1-E).rank-(castZ Z).rank) ≤ b*(1-E).rank + Fintype.card I := by
  let B := 1 - E
  let k := B.rank
  let z := (castZ Z).rank
  obtain ⟨r,c,hD⟩ := full_minor B
  let X := (Z + (2:ℤ)^(a+b) • H).submatrix r c
  have hv : castZ X = (2:ℝ)^b • B.submatrix r c := by
    exact congrArg (fun A : Matrix I I ℝ => A.submatrix r c) he
  have hdet : (X.det : ℝ) = 2^(b*k) * (B.submatrix r c).det := by
    change Int.castRingHom ℝ X.det = _
    rw [RingHom.map_det]
    change (castZ X).det = _
    rw [hv, Matrix.det_smul, Fintype.card_fin,pow_mul]
  have hn : X.det ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at hdet
    exact (mul_ne_zero (by positivity) hD) hdet.symm
  have dv : (2:ℤ)^((a+b)*(k-z)) ∣ X.det := by
    have u := determinant_dvd (Z.submatrix r c) (H.submatrix r c) ((2:ℤ)^(a+b)) z
      (Matrix.rank_submatrix_le (castZ Z) r c)
    rw [Fintype.card_fin] at u
    rw [pow_mul]
    exact u
  have ht : (2:ℤ)^((a+b)*(k-z)) ≤ |X.det| := Int.le_of_dvd (abs_pos.mpr hn) (by
    rcases le_total 0 X.det with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg])
  have hs : (2:ℝ)^((a+b)*(k-z)) ≤ |(X.det:ℝ)| := by exact_mod_cast ht
  rw [hdet,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(b*k))] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left (minor_det E r c hm) (by positivity))
  rw [← pow_add] at hu
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hu

/-- Finite matrix converse, with no loss on the integral grid. -/
theorem two_errors (Z H : Matrix I I ℤ) (a b : ℕ) (ha : 0 < a) (E : Matrix I I ℝ)
    (he : castZ (Z + (2:ℤ)^(a+b) • H) = (2:ℝ)^b • (1-E)) :
    (Fintype.card I : ℝ) ≤ (castZ Z).rank + (2*b:ℝ)/a*Fintype.card I + mass E := by
  by_cases hb : b = 0
  · subst b
    simp only [add_zero,pow_zero,one_smul] at he
    have t := mod_two Z H a ha
    rw [he,sub_sub_cancel] at t
    simpa using t
  by_cases hm : mass E ≤ Fintype.card I
  · have h := minor_count Z H a b E he hm
    have hp := pow_gap _ _ _ _ _ ha h (1-E).rank_le_card_width (by omega)
    have hh := identity_rank (1-E)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add_left hp _)
  · exact (le_of_not_ge hm).trans (le_add_of_nonneg_left (by positivity))

end PLGADistortion
