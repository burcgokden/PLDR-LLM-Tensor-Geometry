module

public import Proofs.Covariance

/-! Compression of the two suffix normalizations to the key span. Each
radial factor is written up to its positive overall scale. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires Finset

def radial {T : Type} [Fintype T] (e : ℝ) (x z : T → ℝ) : T → ℝ :=
  z - ((x ⬝ᵥ z) / (x ⬝ᵥ x + e)) • x

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I]

theorem norm_nonneg (x : T → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem compose_radial (e f : ℝ) (he : 0 < e) (hf : 0 < f) (x z : T → ℝ) :
    radial f x (radial e x z) = radial (e*f/(x ⬝ᵥ x + e+f)) x z := by
  have h := norm_nonneg x
  have a : 0 < x ⬝ᵥ x + e := by linarith
  have b : 0 < x ⬝ᵥ x + f := by linarith
  have c : 0 < x ⬝ᵥ x + e + f := by linarith
  have d : 0 < x ⬝ᵥ x + e*f/(x ⬝ᵥ x + e+f) := by positivity
  simp only [radial,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_sub,← add_smul]
  congr 2
  field_simp
  ring

theorem compression (E : Matrix T I ℝ) (hE : Eᵀ * E = 1) (x : T → ℝ) :
    (Eᵀ *ᵥ x) ⬝ᵥ (Eᵀ *ᵥ x) ≤ x ⬝ᵥ x := by
  let v := Eᵀ *ᵥ x
  have a (y : T → ℝ) (z : I → ℝ) : y ⬝ᵥ E *ᵥ z = (Eᵀ *ᵥ y) ⬝ᵥ z := by
    rw [dotProduct_mulVec,mulVec_transpose]
  have e : Eᵀ *ᵥ E *ᵥ v = v := by rw [mulVec_mulVec,hE,one_mulVec]
  have h := norm_nonneg (x-E *ᵥ v)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (E *ᵥ v) x,a,a,e] at h
  change v ⬝ᵥ v ≤ x ⬝ᵥ x
  change 0 ≤ x ⬝ᵥ x - v ⬝ᵥ v - (v ⬝ᵥ v - v ⬝ᵥ v) at h
  linarith

theorem suffix (E : Matrix T I ℝ) (hE : Eᵀ * E = 1) (x : T → ℝ)
    (e f : ℝ) (he : 0 < e) (hf : 0 < f) (z : I → ℝ)
    (hz : Eᵀ *ᵥ radial f x (radial e x (E *ᵥ z)) = 0) : z = 0 := by
  rw [compose_radial e f he hf] at hz
  let c := x ⬝ᵥ x + e*f/(x ⬝ᵥ x + e+f)
  let v := Eᵀ *ᵥ x
  have hc : v ⬝ᵥ v < c := by
    apply lt_of_le_of_lt (compression E hE x)
    have a := norm_nonneg x
    exact lt_add_of_pos_right _ (by positivity)
  rw [radial,mulVec_sub,mulVec_mulVec,hE,one_mulVec,mulVec_smul,sub_eq_zero,
    dotProduct_mulVec,← mulVec_transpose] at hz
  change z = ((v ⬝ᵥ z)/c) • v at hz
  have ht : v ⬝ᵥ z = 0 := by
    have a : v ⬝ᵥ z = (v ⬝ᵥ z)/c*(v ⬝ᵥ v) := by
      conv_lhs => rw [hz,dotProduct_smul,smul_eq_mul]
    have hpos := lt_of_le_of_lt (norm_nonneg v) hc
    rw [div_mul_eq_mul_div,eq_div_iff hpos.ne'] at a
    exact (mul_eq_zero.mp (show (v ⬝ᵥ z)*(c-v ⬝ᵥ v) = 0 by rw [mul_sub,a,sub_self])).resolve_right
      (sub_ne_zero.mpr hc.ne')
  rw [hz,ht,zero_div,zero_smul]

end PLDR.Visible
