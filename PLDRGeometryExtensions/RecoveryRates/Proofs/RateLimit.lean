module
public import Proofs.InfiniteRates

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

open Real

lemma bounded_rate (u : ℕ → ℕ) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → x^n ≤ (u n:ℝ) ∧ (u n:ℝ) ≤ c*x^n) : rate u x := by
  have ht : Tendsto (fun n : ℕ => c ^ (1/(n:ℝ)) * x) atTop (𝓝 x) := by
    have hh := ((tendsto_const_nhds (x:=c)).rpow
      tendsto_one_div_atTop_nhds_zero_nat (.inl hc.ne')).mul_const x
    simpa using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=x)) ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have he := rpow_le_rpow (pow_nonneg hx n) (h n hn).1 (show 0 ≤ (1/(n:ℝ)) by positivity)
    rw [one_div,pow_rpow_inv_natCast hx hn.ne'] at he
    simpa only [one_div] using he
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have he := rpow_le_rpow (Nat.cast_nonneg _) (h n hn).2 (show 0 ≤ (1/(n:ℝ)) by positivity)
    rw [mul_rpow hc.le (pow_nonneg hx _),one_div,pow_rpow_inv_natCast hx hn.ne'] at he
    simpa only [one_div] using he

lemma squeeze_budget (u : ℕ → ℕ) {d g : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hl : g ≤ d)
    (h : ∀ n : ℕ, 0 < n → ⌈(d/g)^n⌉₊ ≤ u n ∧ u n ≤ 2 * ⌈(2*d^n+1)/g^n⌉₊) :
    rate u (d/g) := by
  apply bounded_rate u (c:=8) (by positivity) (by norm_num)
  intro n hn
  refine ⟨Nat.ceil_le.mp (h n hn).1,?_⟩
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h n hn).2
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2*d^n+1)/g^n by positivity)
  have h1 : (2*d^n+1)/g^n ≤ 3*(d/g)^n := by
    rw [div_pow,← mul_div_assoc]
    gcongr
    linarith [one_le_pow₀ hd (n:=n)]
  have h2 := one_le_pow₀ ((one_le_div hg).mpr hl) (n:=n)
  linarith

section
variable [Fintype I] [Fintype T] [Fintype L] [Nonempty I] [Nonempty T]

omit [Nonempty I] [Nonempty T] in
lemma extract_min [CommRing K] {F : Tensor K I I L} {n m : ℕ} (h : feasible F T n m) :
    feasible F T n (minimum F T n) ∧ minimum F T n ≤ m :=
  ⟨Nat.sInf_mem (s:={m | feasible F T n m}) ⟨m,h⟩,Nat.sInf_le h⟩

variable [Field K]

lemma field_bounds (F : Tensor K I I L) (T : Type) [Fintype T] [Nonempty T]
    (hg : 0 < gamma F) (n : ℕ) :
    feasible F T n (minimum F T n) ∧
    ⌈((Fintype.card I:ℝ)/gamma F)^n⌉₊ ≤ minimum F T n ∧
    minimum F T n ≤ ⌈(2*(Fintype.card I:ℝ)^n+1)/gamma F^n⌉₊ := by
  let m := ⌈(2*(Fintype.card I:ℝ)^n+1)/gamma F^n⌉₊
  have h : splits (power F n) m := by
    apply field_split
    rw [gamma_power,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  obtain ⟨hu,he⟩ := extract_min (F:=F) (T:=T) (n:=n)
    (splits_recover h (Fin n → T))
  refine ⟨hu,?_,he⟩
  rw [Nat.ceil_le,div_pow]
  exact (div_le_iff₀ (by positivity)).mpr (power_lower hu)

/-- Sharp exponential rate. No assumption on characteristic or field size. -/
theorem field_rate (F : Tensor K I I L) (T : Type) [Fintype T] [Nonempty T] (hg : 0 < gamma F) :
    (∀ n : ℕ, 0 < n → feasible F T n (minimum F T n) ∧
      ⌈((Fintype.card I:ℝ)/gamma F)^n⌉₊ ≤ minimum F T n ∧
      minimum F T n ≤ ⌈(2*(Fintype.card I:ℝ)^n+1)/gamma F^n⌉₊) ∧
    rate (minimum F T) ((Fintype.card I:ℝ)/gamma F) := by
  refine ⟨fun n _ => field_bounds F T hg n,squeeze_budget _
    (by exact_mod_cast (Fintype.card_pos (α:=I))) hg (gamma_cap F) ?_⟩
  intro n _
  have h := field_bounds F T hg n
  exact ⟨h.2.1,h.2.2.trans (by omega)⟩

end

end BilinearRates
