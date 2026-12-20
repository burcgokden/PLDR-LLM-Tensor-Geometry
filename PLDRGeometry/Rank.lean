module

public import PLDRGeometry.Rows

@[expose] public section

/-! Two rank examples illustrating the difference between coefficient
restriction and movement of sites. -/
noncomputable section
open Matrix Finset
namespace PLDR
variable {I : Type} [Fintype I] [DecidableEq I]

def perturbed (I : Type) [DecidableEq I] (η : ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => 1 + if i = j then η else 0

theorem perturbed_rank {η : ℝ} (h : 0 < η) :
    (perturbed I η).rank = Fintype.card I := by
  let n : ℝ := Fintype.card I
  let B : Matrix I I ℝ := Matrix.of fun i j =>
    ((if i = j then 1 else 0) - 1/(η+n)) / η
  have hp : 0 < η + n := by unfold n; positivity
  apply Matrix.rank_of_isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Matrix.isUnit_det_of_left_inverse (B := B)
  ext i j
  simp only [Matrix.mul_apply,B,Matrix.of_apply,perturbed,mul_add,mul_one,mul_ite,mul_zero,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_div,sum_sub_distrib,sum_const,
    sum_ite_eq,card_univ,nsmul_eq_mul,Matrix.one_apply]
  change (1 - n / (η+n)) / η + ((if i = j then 1 else 0) - 1/(η+n)) / η * η = _
  split <;> field_simp <;> ring

theorem perturbed_energy [Nonempty I] (η : ℝ) :
    energy (perturbed I η) = ((Fintype.card I : ℝ)-1) * η^2 := by
  have hd (i j : I) : distSq (perturbed I η i) (perturbed I η j) =
      2*η^2 - (if j = i then 2*η^2 else 0) := by
    by_cases h : j = i
    · subst j; simp [distSq,sq]
    have hh (k : I) : (perturbed I η i k - perturbed I η j k)^2 =
        (if k = i then η^2 else 0) + (if k = j then η^2 else 0) := by
      by_cases h₁ : k = i
      · subst k; simp [perturbed,h,Ne.symm h]
      by_cases h₂ : k = j
      · subst k; simp [perturbed,h,Ne.symm h]
      simp [perturbed,h₁,Ne.symm h₁,h₂,Ne.symm h₂]
    simp [distSq,sq,hh,h,sum_add_distrib,two_mul]
  have hp := all_pairs (perturbed I η)
  simp only [hd,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at hp
  apply mul_left_cancel₀ (by positivity : 2*(Fintype.card I : ℝ) ≠ 0)
  linarith only [hp]

def twos (I : Type) : Matrix I I ℝ := Matrix.of fun _ _ => 2

omit [DecidableEq I] in
theorem twos_rank [Nonempty I] : (twos I).rank = 1 := by
  classical
  let u : Matrix I Unit ℝ := Matrix.of fun _ _ => 2
  let v : Matrix Unit I ℝ := Matrix.of fun _ _ => 1
  have h : twos I = u * v := by ext; simp [twos,u,v,Matrix.mul_apply]
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left u v).trans (by simpa using Matrix.rank_le_card_width u)
  · obtain ⟨a⟩ := ‹Nonempty I›
    let l : Matrix Unit I ℝ := Matrix.of fun _ i => if i = a then 1/2 else 0
    let r : Matrix I Unit ℝ := Matrix.of fun i _ => if i = a then 1 else 0
    have he : l * twos I * r = 1 := by
      ext; norm_num [l,r,twos,Matrix.mul_apply,mul_ite,ite_mul]
    have hm := (Matrix.rank_mul_le_left (l * twos I) r).trans (Matrix.rank_mul_le_right l _)
    rw [he,Matrix.rank_one,Fintype.card_unit] at hm
    exact hm

theorem rank_jump [Nonempty I] :
    (twos I).rank = 1 ∧ (Matrix.of (fun i j : I =>
      Real.exp ((1 : Matrix I I ℝ) i j * Real.log (twos I i j)))).rank = Fintype.card I := by
  refine ⟨twos_rank,?_⟩
  have he : Matrix.of (fun i j : I =>
      Real.exp ((1 : Matrix I I ℝ) i j * Real.log (twos I i j))) = perturbed I 1 := by
    ext i j
    by_cases h : i = j <;> norm_num [twos,perturbed,Matrix.one_apply,h,Real.exp_log]
  rw [he,perturbed_rank (by norm_num)]

end PLDR
