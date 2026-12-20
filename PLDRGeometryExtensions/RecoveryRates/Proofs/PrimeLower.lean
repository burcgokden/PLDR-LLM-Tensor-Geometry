module
public import Proofs.RateLimit

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

variable [Fintype I] [Fintype L] [Fintype T]

lemma reduce_recovery [Fintype J] (F : Tensor ℤ I I L) (G : Tensor ℤ I I J)
    {m : ℕ} (h : recovers F G m) (p : ℕ) :
    recovers (reduction F p) (reduction G p) m := by
  obtain ⟨P,Q,R,e⟩ := h
  let f := Int.castRingHom (ZMod p)
  refine ⟨fun t => (P t).map f,Q.map f,fun t => (R t).map f,?_⟩
  intro x
  ext j i
  simpa [f,reduction,changeRing,Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply] using
    congrArg (fun M => f (M j i)) (e x)

lemma reduce_feasible (F : Tensor ℤ I I L) (p : ℕ) {n m : ℕ}
    (h : feasible F T n m) : feasible (reduction F p) T n m := by
  have e := reduce_recovery _ _ h p
  have he : reduction (tokens (power F n) (Fin n → T)) p =
      tokens (power (reduction F p) n) (Fin n → T) := by
    funext x;ext i j
    by_cases h : x.1=j.1 <;> simp [reduction,changeRing,tokens,power,h]
  have ht : reduction (tokens (outer (Fin n → I)) (Fin n → T)) p =
      tokens (outer (K:=ZMod p) (Fin n → I)) (Fin n → T) := by
    funext x;ext i j
    by_cases ht : x.1=j.1 <;> by_cases hi : i=(x.2,j.2) <;>
      simp [reduction,changeRing,tokens,outer,ht,hi]
  rwa [he,ht] at e

omit [Fintype I] [Fintype L] in
lemma reduction_power (F : Tensor ℤ I I L) (n p : ℕ) :
    reduction (power F n) p = power (reduction F p) n := by
  funext x;ext
  simp [reduction,power,changeRing]

variable [Nonempty I]

lemma prime_finite (F : Tensor ℤ I I L) : (Set.range (primeRate F)).Finite := by
  apply (possible_finite (Fintype.card I) (Fintype.card L)).subset
  rintro _ ⟨p,rfl⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  exact ratios_subset (reduction F p.val) (gamma_mem _)

theorem worst_prime (F : Tensor ℤ I I L) :
    ∃ p : Nat.Primes, gammaStar F = primeRate F p ∧
      ∀ q : Nat.Primes, gammaStar F ≤ primeRate F q := by
  have hf := prime_finite F
  have hn : (Set.range (primeRate F)).Nonempty :=
    ⟨_,⟨⟨2,Nat.prime_two⟩,rfl⟩⟩
  obtain ⟨x,hx,h⟩ := hf.toFinset.exists_min_image id (by simpa using hn)
  simp only [hf.mem_toFinset,id_eq] at hx h
  have he : gammaStar F = x := (show IsLeast (Set.range (primeRate F)) x from
    ⟨hx,fun _ hu => h _ hu⟩).csInf_eq
  obtain ⟨p,rfl⟩ := hx
  exact ⟨p,he,fun q => he.trans_le (h _ ⟨q,rfl⟩)⟩

lemma star_cap (F : Tensor ℤ I I L) : 0 ≤ gammaStar F ∧ gammaStar F ≤ Fintype.card I := by
  obtain ⟨p,hp,_⟩ := worst_prime F
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [hp]
  exact ⟨gamma_nonneg (reduction F p.val),gamma_cap (reduction F p.val)⟩

variable [Nonempty T]

theorem integral_lower {F : Tensor ℤ I I L} {n m : ℕ} (h : feasible F T n m) :
    (Fintype.card I:ℝ)^n ≤ m * gammaStar F ^ n := by
  obtain ⟨p,hp,_⟩ := worst_prime F
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [hp]
  exact power_lower (reduce_feasible F p.val h)

theorem star_zero {F : Tensor ℤ I I L} (hg : gammaStar F = 0)
    {n : ℕ} (hn : 0 < n) (m : ℕ) : ¬ feasible F T n m := by
  intro h
  have he := integral_lower h
  rw [hg,zero_pow hn.ne',mul_zero] at he
  exact (not_lt.mpr he) (by positivity)

end BilinearRates
