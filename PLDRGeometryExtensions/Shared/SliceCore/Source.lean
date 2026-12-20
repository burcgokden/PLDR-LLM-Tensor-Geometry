module

public import SliceCore.Polar

/-! Integer extraction and the converse factorization over the rationals. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix Finset
variable {d : ℕ} {c : Bool}

theorem symmetric_block (b : Slot d c) (x y : Index d) :
    block d c b x y = block d c b y x := by
  unfold block
  rw [show s(x,y) = s(y,x) from Sym2.eq_swap]

theorem base_extract (d : ℕ) (c : Bool) :
    ∃ (W : Matrix (Index d) (Index d) ℤ) (M : Matrix (Cell d) (Slot d c) ℤ),
      asRat (flat (block d c)) =
        kronecker (asRat W) (asRat W) * polar d c * asRat M := by
  cases c
  · refine ⟨1,flat (block d false),?_⟩
    have h : asRat (1 : Matrix (Index d) (Index d) ℤ) = 1 :=
      Matrix.map_one _ (by simp) (by simp)
    rw [h,kronecker,one_kronecker_one,Matrix.one_mul]
    ext ⟨x,y⟩ b
    rw [polar_test]
    simp only [flat,asRat,Matrix.map_apply,Int.coe_castRingHom,of_apply,Bool.false_eq_true,
      ite_false,sub_zero,symmetric_block b y x]
    ring
  · obtain ⟨U,W,hW,_,h⟩ := extract (0 : Index d)
    let F (b : Slot d true) : Matrix (Index d) (Index d) ℤ := Matrix.of (block d true b)
    have hs (b : Slot d true) : (F b)ᵀ = F b := by
      ext i j
      exact symmetric_block b j i
    have hz (b : Slot d true) : F b 0 0 = 0 := by
      exact ite_eq_right (fun e => b.property ⟨rfl,e.symm⟩)
    choose M hM using fun b => h (F b) (hs b) (hz b)
    let L : Matrix (Cell d) (Slot d true) ℤ := Matrix.of fun i b => M b i.1 i.2
    refine ⟨W,L,?_⟩
    rw [Matrix.mul_assoc]
    ext ⟨x,y⟩ b
    have hl (i j : Index d) :
        (polar d true * asRat L) (i,j) b = (U * F b * Uᵀ) i j := by
      rw [polar_test]
      simpa only [L,of_apply,ite_true,PLDR.Integral.row,Index,Fintype.card_fin] using (hM b).2 i j
    rw [congruence _ W _ b hl,← Matrix.mul_assoc,← Matrix.mul_assoc,hW,
      Matrix.one_mul,Matrix.mul_assoc,← Matrix.transpose_mul,hW,Matrix.transpose_one,Matrix.mul_one]
    rfl

theorem word_extract (d N : ℕ) (c : Bool) :
    ∃ (W : Matrix (Fin N → Index d) (Fin N → Index d) ℤ)
      (M : Matrix (Fin N → Cell d) (Fin N → Slot d c) ℤ),
      asRat (flat (words (block d c) N)) =
        kronecker (asRat W) (asRat W) * powerMat (polar d c) N * asRat M := by
  obtain ⟨W,M,h⟩ := base_extract d c
  refine ⟨tensor W N,tensor M N,?_⟩
  rw [power_flat,h,power_out,power_in]
  congr 1
  ext i j
  simp [powerOut,asRat,tensor]

theorem polar_symmetric (d : ℕ) (c : Bool) (i j : Index d) (b : Cell d) :
    polar d c (i,j) b = polar d c (j,i) b := by
  simp only [polar,of_apply,add_comm]

theorem polar_sum (d : ℕ) (b : Cell d) : ∑ x, polar d true x b = 0 := by
  simp only [Fintype.sum_prod_type,polar,of_apply,ite_true,← Finset.sum_div,Finset.sum_add_distrib]
  simp
  have hp : (d : ℚ) + 2 ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hp,sub_self]

theorem polar_factor (d : ℕ) (c : Bool) :
    ∃ (D : Matrix (Cell d) (Slot d c) ℚ) (Z : Matrix (Slot d c) (Cell d) ℚ),
      polar d c = D * Z := by
  let S := asRat (flat (block d c))
  let Z : Matrix (Slot d c) (Cell d) ℚ := Matrix.of fun p b =>
    Sym2.lift ⟨fun i j => polar d c (i,j) b,fun i j => polar_symmetric d c i j b⟩ p.val
  let o : Cell d := (0,0)
  let E : Matrix (Cell d) (Cell d) ℚ := Matrix.of fun x _ => if c = true ∧ x = o then 1 else 0
  have corr (x b : Cell d) :
      (S * Z) x b = polar d c x b - E x o * polar d c o b := by
    obtain ⟨i,j⟩ := x
    by_cases h : ¬(c = true ∧ s(i,j) = s(0,0))
    · let a : Slot d c := ⟨s(i,j),h⟩
      have e : ¬(c = true ∧ (i,j) = o) := by
        simpa [o,Sym2.eq_iff] using h
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [S,asRat,flat,block,a,Z,E,e]
      · intro p _ hp
        have k : s(i,j) ≠ p.val := fun w => hp (Subtype.ext w.symm)
        simp [S,asRat,flat,block,k]
      · simp
    · push Not at h
      have e : i = 0 ∧ j = 0 := by simpa [Sym2.eq_iff] using h.2
      obtain ⟨rfl,rfl⟩ := e
      have k (p : Slot d c) : s((0 : Index d),0) ≠ p.val :=
        fun he => p.property ⟨h.1,he.symm⟩
      simp [S,asRat,flat,block,k,E,h.1,o,Matrix.mul_apply]
  refine ⟨(1-E)*S,Z,?_⟩
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul]
  ext x b
  rw [Matrix.sub_apply,corr,Matrix.mul_apply]
  simp only [corr]
  by_cases h : c = true ∧ x = o
  · obtain ⟨rfl,rfl⟩ := h
    simp [E,Finset.sum_sub_distrib,ite_mul,polar_sum]
  · simp [E,h]

end IntegralSlices
