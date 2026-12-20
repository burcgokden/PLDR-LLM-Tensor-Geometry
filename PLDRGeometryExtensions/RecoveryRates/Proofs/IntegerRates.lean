module
public import Proofs.IntegralPatch

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

variable [Fintype I] [Fintype L] [Nonempty I]

theorem integral_system (F : Tensor ℤ I I L) (hg : 0 < gammaStar F) (n : ℕ) :
    splits (power F n) (2 * ⌈(2*(Fintype.card I:ℝ)^n+1)/gammaStar F^n⌉₊) := by
  apply patch
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [reduction_power]
  apply finite_split
  rw [gamma_power,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have he : gammaStar F ≤ gamma (reduction F p) := by
    obtain ⟨_,_,h⟩ := worst_prime F
    exact h ⟨p,hp⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le he n)
    (Nat.cast_nonneg _))
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

lemma integer_bounds (F : Tensor ℤ I I L) (T : Type) [Fintype T] [Nonempty T]
    (hg : 0 < gammaStar F) (n : ℕ) :
    feasible F T n (minimum F T n) ∧
    ⌈((Fintype.card I:ℝ)/gammaStar F)^n⌉₊ ≤ minimum F T n ∧
    minimum F T n ≤ 2 * ⌈(2*(Fintype.card I:ℝ)^n+1)/gammaStar F^n⌉₊ := by
  obtain ⟨hu,he⟩ := extract_min (F:=F) (T:=T) (n:=n)
    (splits_recover (integral_system F hg n) (Fin n → T))
  refine ⟨hu,?_,he⟩
  rw [Nat.ceil_le,div_pow]
  exact (div_le_iff₀ (by positivity)).mpr (integral_lower hu)

theorem integer_rate (F : Tensor ℤ I I L) (T : Type) [Fintype T] [Nonempty T]
    (hg : 0 < gammaStar F) :
    (∀ n : ℕ, 0 < n → feasible F T n (minimum F T n) ∧
      ⌈((Fintype.card I:ℝ)/gammaStar F)^n⌉₊ ≤ minimum F T n ∧
      minimum F T n ≤ 2 * ⌈(2*(Fintype.card I:ℝ)^n+1)/gammaStar F^n⌉₊) ∧
    rate (minimum F T) ((Fintype.card I:ℝ)/gammaStar F) := by
  exact ⟨fun n _ => integer_bounds F T hg n, squeeze_budget _
    (by exact_mod_cast (Fintype.card_pos (α:=I))) hg (star_cap F).2
    fun n _ => (integer_bounds F T hg n).2⟩

end BilinearRates
