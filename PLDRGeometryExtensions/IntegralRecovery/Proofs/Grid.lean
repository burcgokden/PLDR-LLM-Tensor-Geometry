module
public import Proofs.Uniform

@[expose] public section
/- Reduction modulo two gives a rank bound on each diagonal slice.
Each independent row of an integer residual costs at least one unit of mass. -/
noncomputable section
namespace PLGADistortion
open Matrix Finset IntegralSlices

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma integer_mass (Z : Matrix I I ℤ) :
    ((castZ Z).rank : ℝ) ≤ mass (castZ Z) := by
  classical
  obtain ⟨r,h⟩ := choose_rows (castZ Z)
  have row (i : Fin (castZ Z).rank) : (1:ℝ) ≤ ∑ j, ((castZ Z) (r i) j)^2 := by
    obtain ⟨j,hj⟩ : ∃ j, Z (r i) j ≠ 0 := by
      by_contra! hn
      apply h.ne_zero i
      funext j
      change (castZ Z) (r i) j = 0
      simp [castZ]
      exact hn j
    refine le_trans ?_ (single_le_sum (f := fun j => ((castZ Z) (r i) j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
    have hh : (1:ℤ) ≤ Z (r i) j ^ 2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero hj)
    simp only [castZ,Matrix.map_apply,Int.coe_castRingHom]
    exact_mod_cast hh
  unfold mass
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin (castZ Z).rank, (1:ℝ) := by simp
    _ ≤ ∑ i, ∑ j, ((castZ Z) (r i) j)^2 := sum_le_sum fun i _ => row i
    _ ≤ _ := by
      rw [← sum_map (f := fun i => ∑ j, ((castZ Z) i j)^2) _ r]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma grid_rank (Z H : Matrix I I ℤ) (a b : ℕ) (ha : 0 < a) (E : Matrix I I ℝ)
    (he : castZ (Z + (2:ℤ)^(a+b) • H) = (2:ℝ)^b • (1-E)) :
    (Fintype.card I : ℝ) ≤ (castZ Z).rank + (2:ℝ)^(2*b) * mass E := by
  let Y := (1 : Matrix I I ℤ) - (2:ℤ)^a • H
  have hf := mod_two Y H a ha
  have h1 : castZ (1 : Matrix I I ℤ) = 1 := by ext i j; simp [castZ,Matrix.one_apply]
  rw [show Y + (2:ℤ)^a • H = 1 from sub_add_cancel _ _,h1,sub_self,
      show mass (0 : Matrix I I ℝ) = 0 by simp [mass],add_zero] at hf
  let W := (2:ℤ)^b • Y - Z
  have eq : castZ Z + castZ W = (2:ℝ)^b • castZ Y := by
    ext i j
    simp only [W,castZ,Matrix.add_apply,Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,
      smul_eq_mul,Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring
  have grid : castZ W = (2:ℝ)^b • E := by
    have eq' : castZ W = (2:ℝ)^b • (1 : Matrix I I ℝ) - castZ (Z + (2:ℤ)^(a+b) • H) := by
      ext i j
      simp only [W,Y,castZ,Matrix.map_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,Int.coe_castRingHom,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
        Matrix.one_apply,apply_ite Int.cast,Int.cast_one,Int.cast_zero,pow_add]
      ring
    rw [eq',he,smul_sub,sub_sub_cancel]
  have hr : (castZ Z + castZ W).rank ≤ (castZ Z).rank + (castZ W).rank := by
    -- Rank argument as in PLGASelection.rank_plus in SpectralCore.Cutoff.
    simp only [← finrank_range_mulVecLin]
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by simp [mulVecLin_add]⟩
  rw [eq,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by positivity))] at hr
  have hm := integer_mass W
  rw [show mass (castZ W) = (2:ℝ)^(2*b) * mass E by
        rw [grid, mul_comm 2 b, pow_mul]
        simp only [mass,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_sum]] at hm
  exact hf.trans ((Nat.cast_le.mpr hr).trans (by rw [Nat.cast_add]; exact add_le_add le_rfl hm))


variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {d N m a b : ℕ} {c ints noG : Bool}

/-- A fixed dyadic grid forces positive loss below the exact dimension threshold. -/
theorem grid_lower (hd : 1 ≤ d) (ha : 0 < a) :
    ideal d N m c / (2:ℝ)^(2*b) ≤ distortion T d N m a b c ints noG := by
  obtain ⟨x,hx,_⟩ := attainable (T:=T) (N:=N) (m:=m) (a:=a) (b:=b)
    (c:=c) (ints:=ints) (noG:=noG) hd
  refine le_csInf ⟨x,hx⟩ ?_
  intro y h
  have hn := not_negative h
  rw [div_le_iff₀ (by positivity),ideal]
  refine max_le (mul_nonneg hn (by positivity)) ?_
  obtain ⟨Z,H,D,E,hD,hz,_,he,rfl⟩ := h
  let n : ℝ := Fintype.card (W d N × W d N)
  have conv : castZ (Z + (2:ℤ)^(a+b) • H) = (2:ℝ)^b • (token T 1 - E) := by
    rw [he,add_sub_cancel_right,smul_add,← hz,smul_smul,← pow_add,add_comm b a]
    ext i j
    simp only [castZ,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have diag (t : T) :
      (1-m*density d c ^ N)*n ≤ (2:ℝ)^(2*b) * ∑ u, mass (slice E t u) := by
    have hc : castZ (slice Z t t + (2:ℤ)^(a+b) • slice H t t) =
        (2:ℝ)^b • (1-slice E t t) := by
      have h1 : slice (token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℝ)) t t = 1 := by
        ext i j; simp [slice,token]
      rw [← h1]
      exact congrArg (fun M => slice M t t) conv
    have lr := grid_rank (slice Z t t) (slice H t t) a b ha _ hc
    have hr : (castZ (slice Z t t)).rank ≤ m*count d c^N := by
      refine (rank_submatrix_le (castZ Z) (fun p : W d N × W d N => ((t,p.1),(t,p.2))) id).trans ?_
      rw [hz,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by positivity))]
      exact image_rank hD
    have hr' : ((castZ (slice Z t t)).rank : ℝ) ≤ m*(count d c : ℝ)^N := by exact_mod_cast hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (f := fun u => mass (slice E t u))
      (fun _ _ => mass_nonneg _) (mem_univ t)) (by positivity))
    rw [sub_mul,one_mul,mul_assoc,show density d c ^ N * n = _ from dim_formula d N c]
    unfold n; linarith
  have hall := sum_le_sum (s := univ) (fun t _ => diag t)
  rw [sum_const,card_univ,nsmul_eq_mul] at hall
  rw [← mul_sum] at hall
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos T (W d N))]
  unfold normSq errorMass
  unfold n at hall
  convert hall using 1 <;> ring

end PLGADistortion
