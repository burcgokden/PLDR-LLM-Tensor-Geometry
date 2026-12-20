module
public import Proofs.FlattenRates

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

open IntegralSlices

lemma gamma_of_threshold [Field K] [Fintype I] [Fintype L] [Nonempty I]
    (F : Tensor K I I L) {x : ℝ} (hx : 1 ≤ x)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ m, feasible F Unit n m ↔ ⌈x^n⌉₊ ≤ m) :
    (Fintype.card I:ℝ) / gamma F = x := by
  have hg : 0 < gamma F := (gamma_nonneg F).lt_of_ne (by
    intro e
    exact zero_impossible e.symm (n:=1) (by decide) _ ((h 1 le_rfl _).mpr le_rfl))
  have ht := (field_rate F Unit hg).2
  have h2 : rate (minimum F Unit) x := by
    refine bounded_rate _ (c:=2) (by linarith) (by norm_num) ?_
    intro n hn
    have hu := extract_min ((h n hn _).mpr le_rfl)
    refine ⟨Nat.ceil_le.mp ((h n hn _).mp hu.1),?_⟩
    apply (Nat.cast_le.mpr hu.2).trans
    linarith [Nat.ceil_lt_add_one (pow_nonneg (show 0 ≤ x by linarith) n),one_le_pow₀ hx (n:=n)]
  exact tendsto_nhds_unique ht h2

lemma real_ceiling (d n m : ℕ) (c : Bool) :
    ceiling d c n ≤ m ↔ ⌈(((d:ℝ)+2)^2/count d c)^n⌉₊ ≤ m := by
  have hp : 0 < (count d c:ℝ) := by exact_mod_cast positive d c
  rw [ceiling_le,Nat.ceil_le,div_pow,div_le_iff₀ (by positivity),← pow_mul,mul_comm 2,
    pow_mul,pow_two]
  norm_cast

theorem polar_expansion (d : ℕ) (c : Bool) (hd : 1 ≤ d) :
    gamma (realForm (polar d c)) = (count d c:ℝ) / ((d:ℝ)+2) := by
  have hr : 0 < (count d c:ℝ) := by exact_mod_cast positive d c
  have hx : 1 ≤ (((d:ℝ)+2)^2/count d c) := by
    rw [one_le_div hr]
    have he := RestrictedImage.double_count d c
    push_cast at he
    cases c <;> simp at he <;> nlinarith [(Nat.cast_nonneg (α:=ℝ) d)]
  have ht := gamma_of_threshold (realForm (polar d c)) hx (by
    intro n hn m
    rw [same_problem,← real_ceiling]
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (2*(d+2)+1)
    have he := PLGAInterpolation.exact_blend ℝ (Fin n → Unit)
      (c:=c) (m:=m) (p:=p) (k:=0) hd hn pr (dvd_zero p)
      (fun h => by have hh := Nat.le_of_dvd (by positivity) h;omega)
    simpa [PLGAInterpolation.blend] using he)
  simp only [Index,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at ht
  apply (eq_div_iff (by positivity)).mpr
  have hpos := (zero_lt_one.trans_le hx)
  have hn : gamma (realForm (polar d c)) ≠ 0 := by
    intro e
    rw [e,div_zero] at ht
    linarith
  field_simp at ht
  linarith

theorem triangular_expansion (d : ℕ) (c : Bool) :
    gamma (realForm (PLGAInterpolation.triangular d c)) = 1 := by
  have hx : 1 ≤ (d:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have h := gamma_of_threshold (realForm (PLGAInterpolation.triangular d c)) hx (by
    intro n hn m
    rw [same_problem,(PLGASeparation.endpoint _ _ _ _ _).1,Nat.ceil_le]
    norm_cast)
  simp only [Index,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at h
  have hn : gamma (realForm (PLGAInterpolation.triangular d c)) ≠ 0 := by
    intro e;rw [e,div_zero] at h;linarith
  field_simp at h
  linarith

theorem expansion_minimum [Field K] [Fintype I] [Fintype L] [Nonempty I]
    (F : Tensor K A I L) :
    ∃ U : Submodule K (I → K), 0 < finrank K U ∧
      gamma F = (finrank K (outputs F U):ℝ) / finrank K U ∧
      ∀ V : Submodule K (I → K), gamma F * finrank K V ≤ (finrank K (outputs F V):ℝ) := by
  obtain ⟨U,h,e⟩ := gamma_mem F
  exact ⟨U,h,e,expands F⟩

end BilinearRates
