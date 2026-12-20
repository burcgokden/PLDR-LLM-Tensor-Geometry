module

public import SliceCore.Rectangular

/-! A rational rectangular test with no additive reserve. We may work
modulo a sufficiently large prime. A failed tuple gives an entire line
of annihilators, including zero, hence at least p witnesses. This
saves a factor of p even when the dimension inequality is tight. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.LargePrime
open Finset Module RestrictedImage Rectangular
variable {K : Type} [Field K] {d n q l : ℕ}

private theorem arithmetic0 {w t l r u z k a b : ℝ} (hw : 0 < w)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (rank : z+u=w) (rk : a+b=r) (codim : b ≤ r*psi t (u/w))
    (capacity : k*w ≤ l*r) (threshold : w ≤ k*t) :
    z*(k+u) ≤ l*a := by
  have e : 1-psi t (u/w) = z/w*(1+t*(u/w)) := by
    rw [show z=w-u by linarith,psi]
    field_simp
    ring
  have p : u ≤ k*(t*(u/w)) := by
    have m := mul_le_mul_of_nonneg_right threshold hu
    field_simp
    linarith
  calc
    _ ≤ k*z*(1+t*(u/w)) := by
      have h := mul_le_mul_of_nonneg_left p hz
      linarith
    _ = k*w*(1-psi t (u/w)) := by rw [e]; field_simp
    _ ≤ l*r*(1-psi t (u/w)) := mul_le_mul_of_nonneg_right capacity (by rw [e]; positivity)
    _ = l*(r-r*psi t (u/w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hl

/-- The uniform codimension estimate for every field and word length.
The rank of the push map counts the independent annihilator equations
per label for a given test Z. -/
theorem local_rank0 {l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (Z : (Word d n → K) →ₗ[K] (Fin q → K))
    (capacity : q*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    let z := finrank K (LinearMap.range Z)
    z*(q+((d+2)^n-z)) ≤ l*finrank K (LinearMap.range (push c Z)) := by
  intro z
  let u := finrank K (LinearMap.ker Z)
  have h : z+u=(d+2)^n := by
    simpa [Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using
      Z.finrank_range_add_finrank_ker
  have hk : finrank K (LinearMap.range (push c Z)) + finrank K (LinearMap.ker (push c Z)) =
      (count d c)^n := by
    simpa only [Box,slots,count,Module.finrank_pi,Fintype.card_fun,Fintype.card_fin] using
      (push c Z).finrank_range_add_finrank_ker
  have t := (weight_range (show (3:ℝ) ≤ ((d+2:ℕ):ℝ) by exact_mod_cast
    (show 3 ≤ d+2 by omega)) c).1
  rw [show (d+2)^n-z=u by omega]
  have ho := arithmetic0 (w:=((d+2:ℕ):ℝ)^n) (r:=(count d c:ℝ)^n)
    (z:=(z:ℝ)) (u:=(u:ℝ)) (k:=(q:ℝ)) (l:=(l:ℝ))
    (a:=(finrank K (LinearMap.range (push c Z)):ℝ))
    (by positivity) t (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast h) (by exact_mod_cast hk) (kernel_bound hd c Z)
    (by exact_mod_cast capacity) (by simpa only [Nat.cast_pow] using threshold)
  exact_mod_cast ho

variable [Fintype K] {V W : Type}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

variable {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

private theorem one_test (l b : ℕ) (g : X →ₗ[K] Y) (h : b ≤ l * finrank K (LinearMap.range g)) :
    Nat.card (Fin l → LinearMap.ker g.dualMap) * (Fintype.card K) ^ b ≤
      Nat.card (Fin l → Dual K Y) := by
  have he := g.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at he
  rw [Nat.card_fun, Nat.card_fun, Module.natCard_eq_pow_finrank (K:=K) (V:=LinearMap.ker g.dualMap),
    Module.natCard_eq_pow_finrank (K:=K) (V:=Dual K Y), Nat.card_eq_fintype_card (α:=K),
    Nat.card_eq_fintype_card (α:=Fin l), Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  rw [← he,add_mul]
  exact (Nat.add_le_add_left h _).trans_eq (by ring)

variable (g : (V →ₗ[K] W) → X →ₗ[K] Y) (l : ℕ)

private theorem witness_bound
    (h : ∀ Z, let t := finrank K (LinearMap.range Z)
      t * (finrank K W + (finrank K V - t)) ≤ l * finrank K (LinearMap.range (g Z)))
    (t : ℕ) (ht : t ≤ finrank K V) :
    Nat.card (Witness g l t) ≤ 4 * Nat.card (Fin l → Dual K Y) := by
  classical
  have := Module.finite_of_finite K (M:=(V →ₗ[K] W))
  have := Module.finite_of_finite K (M:=Dual K Y)
  let _ := Fintype.ofFinite (Stratum K V W t)
  let e := t * (finrank K W + (finrank K V - t))
  let p := Fintype.card K
  have hpos : 0 < p := Fintype.card_pos
  apply le_of_mul_le_mul_right _ (show 0 < p^e by positivity)
  unfold Witness
  rw [Nat.card_sigma, sum_mul]
  calc
    _ ≤ ∑ _ : Stratum K V W t, Nat.card (Fin l → Dual K Y) := by
      refine sum_le_sum fun Z _ => one_test l _ (g Z.val) ?_
      have H := h Z.val
      simp only [Z.property] at H
      exact H
    _ = Nat.card (Stratum K V W t) * Nat.card (Fin l → Dual K Y) := by
      simp
    _ ≤ 4 * p^e * Nat.card (Fin l → Dual K Y) :=
      Nat.mul_le_mul_right _ (rank_bound t ht)
    _ = _ := by ring

private theorem avoid
    (h : ∀ Z, let t := finrank K (LinearMap.range Z)
      t * (finrank K W + (finrank K V - t)) ≤ l * finrank K (LinearMap.range (g Z)))
    (hs : ∀ (s : K) Z x, g (s • Z) x = s • g Z x)
    (hp : 4 * (finrank K V + 1) < Fintype.card K) :
    ∃ A, ¬fails g l A := by
  classical
  by_contra! bad
  have := Module.finite_of_finite K (M:=(V →ₗ[K] W))
  have := Module.finite_of_finite K (M:=Dual K Y)
  let U := Fin l → Dual K Y
  let T := Σ j : Fin (finrank K V+1), Witness g l j.val
  let proj (a : T) (i : Fin l) : Dual K Y := (a.2.2 i).val
  let test (a : T) := a.2.1.val
  choose Z hz ha using (show ∀ a : U, ∃ Z : V →ₗ[K] W, Z ≠ 0 ∧ ∀ i, (g Z).dualMap (a i) = 0 from bad)
  have pick (a : U × K) : ∃ u : T, proj u = a.1 ∧ test u = a.2 • Z a.1 := by
    let z := a.2 • Z a.1
    let j : Fin (finrank K V+1) := ⟨finrank K (LinearMap.range z), Nat.lt_succ_of_le z.finrank_range_le⟩
    have e (i : Fin l) : a.1 i ∈ LinearMap.ker (g z).dualMap := by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro x
      change a.1 i (g (a.2 • Z a.1) x) = 0
      rw [hs,map_smul,show a.1 i (g (Z a.1) x) = 0 from LinearMap.congr_fun (ha a.1 i) x,smul_zero]
    exact ⟨⟨j,⟨z,rfl⟩,fun i => ⟨a.1 i,e i⟩⟩,rfl,rfl⟩
  choose f hf ht using pick
  have le : Nat.card (U × K) ≤ Nat.card T := Nat.card_le_card_of_injective f (by
    rintro ⟨a,s⟩ ⟨b,t⟩ he
    have e : a = b := (hf (a,s)).symm.trans ((congrArg proj he).trans (hf (b,t)))
    subst b
    have eq : s • Z a = t • Z a := (ht (a,s)).symm.trans ((congrArg test he).trans (ht (a,t)))
    exact Prod.ext rfl (smul_left_injective K (hz a) eq))
  unfold T at le
  rw [Nat.card_sigma,Nat.card_prod,Nat.card_eq_fintype_card (α:=K)] at le
  have hle : Nat.card U * Fintype.card K ≤ Nat.card U * (4 * (finrank K V + 1)) := by
    refine le.trans ?_
    calc
      _ ≤ ∑ _ : Fin (finrank K V+1), 4 * Nat.card U :=
        sum_le_sum fun i _ => witness_bound g l h _ (Nat.le_of_lt_succ i.isLt)
      _ = _ := by simp; ring
  exact (Nat.mul_lt_mul_of_pos_left hp (show 0 < Nat.card U from Nat.card_pos)).not_ge hle

variable {l : ℕ}

theorem field_solution (hd : 1 ≤ d) (c : Bool)
    (capacity : q*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ))
    (hp : 4 * ((d+2)^n + 1) < Fintype.card K) :
    ∃ A : Fin l → Fin q → Word d n → K, onto c A := by
  let g := push (K:=K) (d:=d) (n:=n) (q:=q) c
  have h : ∀ Z, let t := finrank K (LinearMap.range Z)
      t * (finrank K (Fin q → K) + (finrank K (Word d n → K) - t)) ≤
        l * finrank K (LinearMap.range (g Z)) := by
    intro Z
    simpa only [Module.finrank_pi,Word,Index,Fintype.card_fun,Fintype.card_fin] using
      local_rank0 hd c Z capacity threshold
  obtain ⟨a,ha⟩ := avoid g l h (fun _ _ _ => rfl) (by simpa [Word,Index] using hp)
  exact ⟨fun i j y => a i (Pi.single y (Pi.single j 1)), reaches a ha⟩

open Matrix Pencil

theorem at_prime (hd : 1 ≤ d) (c : Bool)
    (capacity : q*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) (p : ℕ) (hp : p.Prime)
    (hbig : 4 * ((d+2)^n + 1) < p) :
    ∃ A : Fin l → Fin q → Word d n → ℤ, good p (system (words (block d c) n) A) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,h⟩ := field_solution (K:=ZMod p) hd c capacity threshold (by rwa [ZMod.card])
  let a : Fin l → Fin q → Word d n → ℤ := fun i j x => (A i j x).val
  refine ⟨a,Matrix.mulVec_surjective_iff_exists_right_inverse.mp ?_⟩
  intro T
  obtain ⟨b,hb⟩ := h (Function.curry T)
  refine ⟨Function.uncurry b,?_⟩
  funext ⟨j,x⟩
  rw [← show _ = T (j,x) from hb j x]
  simp only [reduce, system, Matrix.mulVec, dotProduct, of_apply, Fintype.sum_prod_type,
    Function.uncurry, Matrix.map_apply, Int.coe_castRingHom, a, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val, expand, LinearMap.coe_mk, AddHom.coe_mk,
    sum_mul, mul_sum, mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem compression (hd : 1 ≤ d) (c : Bool)
    (capacity : q*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    ∃ (A : Fin l → Fin q → Word d n → ℤ) (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ),
      (system (words (block d c) n) A * Y).det ≠ 0 := by
  obtain ⟨p,hbig,hp⟩ := Nat.exists_infinite_primes (4 * ((d+2)^n + 1) + 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,hB⟩ := at_prime hd c capacity threshold p hp hbig
  let V := words (block d c) n
  let Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ :=
    Matrix.of fun j i => (B j i).val
  have hY : Y.map (Int.castRingHom (ZMod p)) = B := by ext j i; simp [Y]
  have unit : ((system V A * Y).det : ZMod p) = 1 := by
    change Int.castRingHom (ZMod p) (system V A * Y).det = 1
    rw [RingHom.map_det]
    change ((system V A * Y).map (Int.castRingHom (ZMod p))).det = 1
    change (system V A).map (Int.castRingHom (ZMod p)) * B = 1 at hB
    rw [Matrix.map_mul,hY,hB,Matrix.det_one]
  refine ⟨A,Y,?_⟩
  change (system V A * Y).det ≠ 0
  intro e
  rw [e,Int.cast_zero] at unit
  exact zero_ne_one unit

end IntegralSlices.LargePrime
