module

public import Proofs.GridRefinements

/-! An integral change of coordinates gives the centered symmetric projector
with a single missing diagonal entry. Its tensor powers need one bit per copy. -/
@[expose] public section
noncomputable section
open Matrix Finset IntegralSlices
namespace PLGADistortion
variable {d N a b : ℕ}

namespace OneLabel

def unitAt (i x : Index d) : ℤ := if x = i then 1 else 0

def diff (i x : Index d) : ℤ := unitAt i x - unitAt 0 x

def input (d : ℕ) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of fun x i => unitAt 0 x + if i = 0 then 0 else unitAt i x

def left (i j : Index d) : Index d → ℤ :=
  if i = 0 ∨ j = 0 then unitAt 0 else diff i

def right (i j : Index d) : Index d → ℤ :=
  if j = 0 then diff i else diff j

def output (d : ℕ) : Matrix (Cell d) (Cell d) ℤ :=
  Matrix.of fun p q => left q.1 q.2 p.1 * right q.1 q.2 p.2

def twice (d : ℕ) : Matrix (Cell d) (Cell d) ℤ :=
  Matrix.of fun p q => if q = (0,0) then 0 else
    (if p = q then 1 else 0) + (if p = q.swap then 1 else 0)

def proj (d : ℕ) : Matrix (Cell d) (Cell d) ℚ :=
  Matrix.of fun p q => twice d p q / (2 : ℚ)

lemma row_zero (u i j : Index d) : ∑ v, output d (u,v) (i,j) = 0 := by
  simp only [output,of_apply,← Finset.mul_sum,right]
  split <;> simp [diff,unitAt,sum_sub_distrib]

def pair (x : Index d) (f : Index d → ℤ) : ℚ :=
  ∑ u, (input d x u : ℚ) * f u

lemma pair_unit (x i : Index d) : pair x (unitAt i) = input d x i := by
  simp [pair,unitAt,mul_ite]

lemma pair_diff (x i : Index d) : pair x (diff i) = input d x i - (input d x 0 : ℚ) := by
  simp [pair,diff,unitAt,mul_sub,sum_sub_distrib,mul_ite]

lemma action (x y i j : Index d) :
    (kronecker (asRat (input d)) (asRat (input d)) *
      (polar d true * asRat (output d))) (x,y) (i,j) =
      (pair x (left i j) * pair y (right i j) +
       pair x (right i j) * pair y (left i j)) / 2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [polar_test, row_zero, ite_true, Int.cast_zero,zero_div,sub_zero]
  simp only [
    asRat,Matrix.map_apply,
    Int.coe_castRingHom,kronecker,kroneckerMap_apply,output,of_apply,Int.cast_mul,
    mul_div_assoc',← Finset.sum_div,pair]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

lemma realizes :
    kronecker (asRat (input d)) (asRat (input d)) *
      (polar d true * asRat (output d)) = proj d := by
  ext ⟨x,y⟩ ⟨i,j⟩
  rw [action]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [left,right,hi,hj,pair_unit,pair_diff,input,unitAt,proj,twice,
      ite_and] <;> split_ifs <;> norm_num

def entry (p q : Cell d) : ℝ := proj d p q

lemma swap_entry (p q : Cell d) : entry p.swap q = entry p q := by
  have h (z : Cell d) : p.swap = z ↔ p = z.swap :=
    ⟨fun h => by rw [← h,Prod.swap_swap],fun h => by rw [h,Prod.swap_swap]⟩
  simp [entry,proj,twice,h,add_comm]

lemma orthogonal (p q : Cell d) : ∑ r, entry r p * entry r q = entry p q := by
  by_cases hp : p = (0,0)
  · subst p
    have hz (r : Cell d) : entry r (0,0) = 0 := by simp [entry,proj,twice]
    have he : entry (0,0) q = 0 := by
      obtain ⟨x,y⟩ := q
      simp [entry,proj,twice,eq_comm (a:=(0:Index d)),and_comm (a:=y = 0)]
    simp [hz,he]
  have h (r : Cell d) : entry r p =
      ((if r = p then 1 else 0) + (if r = p.swap then 1 else 0)) / 2 := by
    simp [entry,proj,twice,hp]
    split_ifs <;> norm_num
  conv_lhs => arg 2; ext r; rw [h]
  simp [div_mul_eq_mul_div,add_mul,← Finset.sum_div,sum_add_distrib,ite_mul,swap_entry]

lemma trace_entry : ∑ p : Cell d, entry p p = (count d true : ℝ) := by
  have h (p : Cell d) : entry p p =
      (1 + (if p.1 = p.2 then 1 else 0))/2 - if p = (0,0) then 1 else 0 := by
    obtain ⟨x,y⟩ := p
    by_cases he : x = y
    · subst y
      by_cases hx : x = 0 <;> norm_num [entry,proj,twice,hx]
    · have hne : ¬ (x = 0 ∧ y = 0) := by grind
      simp [entry,proj,twice,he,hne]
  have hhalf : 2 * (count d true + 1) = (d+2)*(d+3) := by
    have hm := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (d+2))
    rw [show d+2+1 = d+3 by omega] at hm
    simp only [count,ite_true]
    have hl : 2 ≤ (d+2)*(d+3) := by nlinarith
    omega
  have hc : (2:ℝ) * (count d true + 1 : ℝ) = (d+2:ℝ)*(d+3) := by exact_mod_cast hhalf
  simp only [h,sum_sub_distrib,← Finset.sum_div,sum_add_distrib]
  rw [Fintype.sum_prod_type (fun p : Cell d => (if p.1 = p.2 then (1 : ℝ) else 0))]
  simp [Index]
  linarith

abbrev Pairs (d N : ℕ) := W d N × W d N

def word (x : Pairs d N) (i : Fin N) : Cell d := (x.1 i,x.2 i)

def block (d N : ℕ) : Matrix (Pairs d N) (Pairs d N) ℝ :=
  Matrix.of fun x y => ∏ i, entry (word x i) (word y i)

lemma sum_words (f : Fin N → Cell d → ℝ) :
    ∑ x : Pairs d N, ∏ i, f i (word x i) = ∏ i, ∑ p, f i p := by
  rw [Fintype.prod_sum]
  exact (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Index d) (fun _ => Index d)).symm.sum_comp
    (fun z => ∏ i, f i (z i))

lemma gram : (block d N)ᵀ * block d N = block d N := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.transpose_apply,block,of_apply,← prod_mul_distrib]
  rw [sum_words (fun i p => entry p (word x i) * entry p (word y i))]
  simp only [orthogonal]

lemma residual :
    mass (1 - block d N) = Fintype.card (Pairs d N) - (count d true : ℝ)^N := by
  have tr : (block d N).trace = (count d true : ℝ)^N := by
    simp only [Matrix.trace,diag_apply,block,of_apply]
    rw [sum_words (fun _ p => entry p p)]
    simp [trace_entry]
  rw [mass_trace,transpose_sub,transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,gram,trace_sub,trace_sub,trace_sub,trace_transpose,tr,trace_one]
  simp

variable {T : Type} [Fintype T] [DecidableEq T] {ints : Bool}

lemma image : imageOf d N 1 true ints (token T (block d N)) := by
  let A := kronecker (1 : Matrix T T ℤ) (tensor (input d) N)
  let L := (tensor (output d) N).submatrix id (word (d:=d) (N:=N))
  let Q := (powerMat (proj d) N).submatrix id (word (d:=d) (N:=N))
  have he : token T Q = kronecker (asRat A) (asRat A) * token T (powerMat (polar d true) N) *
      asRat L := by
    have ident : token T (powerMat (proj d) N) =
        kronecker (asRat A) (asRat A) * token T (powerMat (polar d true) N) *
          powerOut (asRat (output d)) N := by
      rw [← realizes, power_in, power_out,← Matrix.mul_assoc,tok_out,tok_in]
      simp only [A,rat_kronecker]
      simp [asRat]
    ext ⟨⟨t,x⟩,⟨u,y⟩⟩ z
    have hz := congrArg (fun M => M ((t,x),(u,y)) (word z)) ident
    simpa [Q,L,token,Matrix.mul_apply,powerOut,asRat,tensor] using hz
  refine ⟨fun _ => castZ A,castZ A,fun _ => castZ L,fun _ _ => ⟨_,rfl⟩,
    fun _ => ⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,?_⟩
  ext ⟨⟨t,x⟩,⟨u,y⟩⟩ z
  have hz := congrArg (fun M => ((M ((t,x),(u,y)) z : ℚ) : ℝ)) he
  simpa [Q,block,word,entry,source,token,castZ,asRat,Matrix.mul_apply,kronecker,
    Matrix.sum_apply,apply_ite Rat.cast,powerMat] using hz

omit [Fintype T] in
lemma grid (hb : N ≤ b) :
    ∃ Z : Out T (W d N) ℤ, castZ Z = (2:ℝ)^b • token T (block d N) := by
  let X : Matrix (Pairs d N) (Pairs d N) ℤ :=
    Matrix.of fun x y => ∏ i, twice d (word x i) (word y i)
  refine ⟨(2:ℤ)^(b-N) • token T X, ?_⟩
  ext ⟨⟨t,x⟩,⟨u,y⟩⟩ z
  by_cases h : t = u
  · simp [castZ,token,h,X,block,entry,proj,prod_div_distrib]
    rw [show (2:ℝ)^b = 2^(b-N)*2^N by rw [← pow_add,Nat.sub_add_cancel hb]]
    field_simp
  · simp [castZ,token,h]

lemma loss (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (hb : N ≤ b) :
    1 - (density d true)^N ∈ lossSet T d N 1 a b true ints true := by
  obtain ⟨Z,hz⟩ := grid (T:=T) (d:=d) hb
  refine ⟨Z,0,token T (block d N),token T (1 - block d N),image,hz,fun _ => rfl,?_,?_⟩
  · ext ⟨⟨t,x⟩,⟨u,y⟩⟩ z
    by_cases h : t = u <;> simp [castZ,token,h]
  have hs (t u : T) : mass (slice (token T (1 - block d N)) t u) =
      if t = u then Fintype.card (Pairs d N) - (count d true : ℝ)^N else 0 := by
    by_cases h : t = u
    · simp only [h,ite_true,← residual]
      simp [mass,slice,token]
    · simp [mass,slice,token,h]
  rw [eq_div_iff (norm_pos _ _).ne',normSq,errorMass]
  simp only [hs,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,Pairs]
  rw [← dim_formula]
  ring

end OneLabel

/-- Both integral and unrestricted sites achieve the centered rank bound at one label. -/
theorem one_label_centered {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ints : Bool}
    (hd : 1 ≤ d) (hb : N ≤ b) :
    distortion T d N 1 a b true ints true = 1 - (density d true)^N := by
  refine le_antisymm (csInf_le ⟨0, fun _ h => not_negative h⟩ (OneLabel.loss T hb)) ?_
  apply le_trans _ (no_correction_lower hd)
  simp [ideal]

end PLGADistortion
