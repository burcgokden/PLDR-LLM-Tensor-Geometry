module

public import SliceCore.RestrictedImage
public import SliceCore.Pencil

/-! Counting obstructions over finite fields in the rectangular sieve. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Rectangular
open Finset Module

private theorem product_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (t : ℕ) :
    1 + 2*x^t ≤ 4 * ∏ i ∈ range t, (1-x^(i+1)) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [prod_range_succ, ← mul_assoc]
    by_cases ht : t = 0
    · subst t; norm_num; linarith
    have hpow : x^t ≤ 1/2 := (pow_le_of_le_one hx (by linarith) ht).trans hx'
    have le : x^(t+1) ≤ x^t/2 := by rw [pow_succ]; nlinarith [pow_nonneg hx t]
    have pos : 0 ≤ x^(t+1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-x^(t+1) by linarith)]

private theorem gl_lower {p : ℕ} (hp : 2 ≤ p) (t : ℕ) :
    (p:ℝ)^(t*t) ≤ 4 * ((∏ i : Fin t, (p^t - p^i.val) : ℕ):ℝ) := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have lo := product_lower (inv_nonneg.mpr hpos.le) (by rw [inv_eq_one_div]; gcongr) t
  have id : ((∏ i : Fin t, (p^t - p^i.val) : ℕ):ℝ) =
      (p:ℝ)^(t*t) * ∏ i ∈ range t, (1-((p:ℝ)⁻¹)^(i+1)) := by
    rw [← prod_range_reflect (fun i => 1-((p:ℝ)⁻¹)^(i+1)) t,
      pow_mul, ← card_range t, prod_fin_eq_prod_range]
    simp only [card_range]
    rw [← show (∏ _ ∈ range t, (p:ℝ)^t) = ((p:ℝ)^t)^t by simp, ← prod_mul_distrib,
      Nat.cast_prod]
    refine prod_congr rfl ?_
    intro i hi
    have hit := mem_range.mp hi
    rw [dite_eq_left hit, Nat.cast_sub (Nat.pow_le_pow_right (by omega) hit.le),
      Nat.cast_pow, Nat.cast_pow, mul_sub, mul_one, inv_pow]
    congr 1
    symm
    rw [mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add, show i+(t-1-i+1) = t by omega]
  rw [id,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity)
    (by linarith [show 0 ≤ ((p:ℝ)⁻¹)^t by positivity])

variable {K V W : Type} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

abbrev Stratum (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (t : ℕ) :=
  {Z : V →ₗ[K] W // finrank K (LinearMap.range Z) = t}

private theorem factor_bound (t : ℕ) :
    Nat.card (Stratum K V W t) * Nat.card (Matrix.GeneralLinearGroup (Fin t) K) ≤
      Nat.card ((Fin t → K) →ₗ[K] W) * Nat.card (V →ₗ[K] (Fin t → K)) := by
  let e (Z : Stratum K V W t) := LinearEquiv.ofFinrankEq (R:=K) (LinearMap.range Z.val)
    (Fin t → K) (by rw [Z.property]; simp)
  let aut := (Matrix.GeneralLinearGroup.toLin (n:=Fin t) (R:=K)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)
  let f (a : Stratum K V W t × Matrix.GeneralLinearGroup (Fin t) K) :=
    ((LinearMap.range a.1.val).subtype.comp
        ((e a.1).symm.toLinearMap.comp (aut a.2).toLinearMap),
      (aut a.2).symm.toLinearMap.comp ((e a.1).toLinearMap.comp a.1.val.rangeRestrict))
  have recover (a : Stratum K V W t × Matrix.GeneralLinearGroup (Fin t) K) :
      (f a).1.comp (f a).2 = a.1.val := by
    ext v
    simp [f]
  rw [← Nat.card_prod, ← Nat.card_prod]
  have := Module.finite_of_finite K (M:=((Fin t → K) →ₗ[K] W))
  have := Module.finite_of_finite K (M:=(V →ₗ[K] (Fin t → K)))
  apply Nat.card_le_card_of_injective f
  rintro ⟨Z,a⟩ ⟨Y,b⟩ he
  have hZY : Z = Y := Subtype.ext (by
    change (Z,a).1.val = (Y,b).1.val
    rw [← recover (Z,a),← recover (Y,b),he])
  subst Y
  congr 1
  apply aut.injective
  apply LinearEquiv.ext
  intro v
  have h := LinearMap.congr_fun (congrArg Prod.fst he) v
  have hh : (e Z).symm (aut a v) =
      (e Z).symm (aut b v) := Subtype.ext h
  exact (e Z).symm.injective hh

theorem rank_bound (t : ℕ) (ht : t ≤ finrank K V) :
    Nat.card (Stratum K V W t) ≤
      4 * (Fintype.card K) ^ (t * (finrank K W + (finrank K V - t))) := by
  have hp : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hg : Fintype.card K ^ (t*t) ≤ 4 * Nat.card (Matrix.GeneralLinearGroup (Fin t) K) := by
    rw [Matrix.card_GL_field]
    exact_mod_cast gl_lower hp t
  have hb := factor_bound (K:=K) (V:=V) (W:=W) t
  rw [Module.natCard_eq_pow_finrank (K:=K) (V:=((Fin t → K) →ₗ[K] W)), Module.natCard_eq_pow_finrank (K:=K)
    (V:=(V →ₗ[K] (Fin t → K)))] at hb
  simp only [Module.finrank_linearMap, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Nat.card_eq_fintype_card, ← pow_add] at hb
  apply le_of_mul_le_mul_right _ (show 0 < Fintype.card K ^ (t*t) by positivity)
  calc
    _ ≤ Nat.card (Stratum K V W t) *
        (4 * Nat.card (Matrix.GeneralLinearGroup (Fin t) K)) := Nat.mul_le_mul_left _ hg
    _ ≤ 4 * Fintype.card K ^ (t * finrank K W + finrank K V * t) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hb
    _ = _ := by
      rw [mul_assoc, ← pow_add, mul_add, add_assoc, ← mul_add, Nat.sub_add_cancel ht, mul_comm t (finrank K V)]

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

abbrev Witness (t : ℕ) :=
  Σ Z : Stratum K V W t, Fin l → LinearMap.ker (g Z.val).dualMap

private theorem witness_bound
    (h : ∀ Z, let t := finrank K (LinearMap.range Z)
      t * (finrank K W + (finrank K V - t)) + 4*t ≤ l * finrank K (LinearMap.range (g Z)))
    (t : ℕ) (ht : t ≤ finrank K V) :
    Nat.card (Witness g l t) * (Fintype.card K)^(4*t) ≤ 4 * Nat.card (Fin l → Dual K Y) := by
  classical
  have := Module.finite_of_finite K (M:=(V →ₗ[K] W))
  have := Module.finite_of_finite K (M:=Dual K Y)
  let _ := Fintype.ofFinite (Stratum K V W t)
  let e := t * (finrank K W + (finrank K V - t))
  let p := Fintype.card K
  have hpos : 0 < p := Fintype.card_pos
  apply le_of_mul_le_mul_right _ (show 0 < p^e by positivity)
  unfold Witness
  rw [Nat.card_sigma, mul_assoc, mul_comm _ (p^e), ← pow_add, sum_mul]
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

private theorem geometric_count (f : ℕ → ℕ) (M p n : ℕ) (hp : 2 ≤ p)
    (h : ∀ i < n, f i * p^(4*(i+1)) ≤ M) :
    (∑ i : Fin n, f i.val) * (p^4-1) ≤ M := by
  have hp' : 1 < (p:ℝ)^4 := one_lt_pow₀ (by exact_mod_cast (show 1 < p from hp)) (by decide)
  have pos : 0 < (p:ℝ)^4 := by linarith
  let u := ((p:ℝ)^4)⁻¹
  have aux : (∑ i ∈ range n, (f i:ℝ)) * ((p:ℝ)^4-1) ≤ M := by
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ range n, ((M:ℝ)*u^i - (M:ℝ)*u^(i+1)) := by
        apply sum_le_sum
        intro i hi
        have hb : (f i:ℝ) * (p:ℝ)^(4*(i+1)) ≤ M := by exact_mod_cast h i (mem_range.mp hi)
        rw [pow_mul] at hb
        have he : (f i:ℝ) ≤ (M:ℝ)*u^(i+1) := by
          rw [show u = _ from rfl, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact hb
        refine (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hp'.le)).trans_eq ?_
        unfold u
        rw [pow_succ]; field_simp
      _ ≤ _ := by
        rw [sum_range_sub' (fun i => (M:ℝ)*u^i)]
        simp only [pow_zero,mul_one]
        exact sub_le_self _ (by unfold u; positivity)
  rw [← Fin.sum_univ_eq_sum_range] at aux
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_sum,Nat.cast_sub (by exact_mod_cast hp'.le),
      Nat.cast_pow,Nat.cast_one]
  exact aux

/-- A tuple fails if a nonzero test annihilates all its independent coordinates. -/
def fails (A : Fin l → Dual K Y) : Prop :=
  ∃ Z : V →ₗ[K] W, Z ≠ 0 ∧ ∀ i, (g Z).dualMap (A i) = 0

/-- The finite-field failure probability is bounded by 4/(p^4-1).
Counting is exact and denominators have been cleared. -/
theorem failure_count
    (h : ∀ Z, let t := finrank K (LinearMap.range Z)
      t * (finrank K W + (finrank K V - t)) + 4*t ≤ l * finrank K (LinearMap.range (g Z))) :
    Nat.card {A // fails g l A} * ((Fintype.card K)^4-1) ≤
      4 * Nat.card (Fin l → Dual K Y) := by
  classical
  have := Module.finite_of_finite K (M:=(V →ₗ[K] W))
  have := Module.finite_of_finite K (M:=Dual K Y)
  let B := {A // fails g l A}
  let T := Σ j : Fin (finrank K V), Witness g l (j.val+1)
  let proj (a : T) (i : Fin l) : Dual K Y := (a.2.2 i).val
  have pick (a : B) : ∃ u : T, proj u = a.val := by
    obtain ⟨Z,hz,ha⟩ := a.property
    let t := finrank K (LinearMap.range Z)
    have ht : t ≠ 0 := fun eq => hz (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp eq))
    have hv : t ≤ finrank K V := Z.finrank_range_le
    let j : Fin (finrank K V) := ⟨t-1,by omega⟩
    have eq : t = j.val+1 := by dsimp [j]; omega
    exact ⟨⟨j,⟨Z,eq⟩,fun i => ⟨a.val i,ha i⟩⟩,rfl⟩
  choose f hf using pick
  have le : Nat.card B ≤ Nat.card T := Nat.card_le_card_of_injective f (by
    intro a b eq
    exact Subtype.ext (by rw [← hf a, ← hf b,eq]))
  unfold T at le
  rw [Nat.card_sigma] at le
  refine (Nat.mul_le_mul_right _ le).trans ?_
  exact geometric_count (fun i => Nat.card (Witness g l (i+1))) _ _ _
    Fintype.one_lt_card fun i hi => witness_bound g l h (i+1) hi

theorem good_exists
    (h : ∀ Z, let t := finrank K (LinearMap.range Z)
      t * (finrank K W + (finrank K V - t)) + 4*t ≤ l * finrank K (LinearMap.range (g Z))) :
    ∃ A, ¬fails g l A := by
  have := Module.finite_of_finite K (M:=Dual K Y)
  by_contra! bad
  have le := failure_count g l h
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv bad), mul_comm] at le
  have pos : 0 < Nat.card (Fin l → Dual K Y) := Nat.card_pos
  have lt : 4 < Fintype.card K ^ 4 - 1 := by
    have hp : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have := Nat.pow_le_pow_left hp 4
    omega
  exact (Nat.mul_lt_mul_of_pos_right lt pos).not_ge le

open RestrictedImage

variable {d n q : ℕ} {c : Bool} {l : ℕ}

abbrev Test (K : Type) [Field K] (d n q : ℕ) :=
  (Word d n → K) →ₗ[K] (Fin q → K)

omit [Fintype K] in
private theorem as_sum {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : Dual K (I → J → K)) (v : I → J → K) :
    a v = ∑ x, ∑ j, a (Pi.single x (Pi.single j 1)) * v x j := by
  have eq : ∑ x, ∑ j, v x j • (Pi.single x (Pi.single j (1:K)) : I → J → K) = v := by
    funext u i
    simp [Pi.single_apply,ite_apply]
  calc
    _ = a (∑ x, ∑ j, v x j • (Pi.single x (Pi.single j (1:K)) : I → J → K)) :=
          congrArg a eq.symm
    _ = _ := by simp [map_sum,mul_comm]

def paired (c : Bool) (a : Fin l → Dual K (Word d n → Fin q → K)) :
    Test K d n q →ₗ[K] Dual K (Fin l → Box d c n → K) where
  toFun Z := {
    toFun b := ∑ i, a i (push c Z (b i))
    map_add' := by intros; simp [sum_add_distrib]
    map_smul' := by intros; simp [mul_sum] }
  map_add' Z T := by
    have add (b : Box d c n → K) : push c (Z+T) b = push c Z b + push c T b := rfl
    ext b
    simp [add,sum_add_distrib]
  map_smul' r Z := by
    have sm (b : Box d c n → K) : push c (r • Z) b = r • push c Z b := rfl
    ext b
    simp [sm,mul_sum]

def entry (x : Word d n) (j : Fin q) : Test K d n q :=
  (LinearMap.single K (fun _ : Fin q => K) j).comp (LinearMap.proj x)

omit [Fintype K] in
theorem reaches (a : Fin l → Dual K (Word d n → Fin q → K))
    (ha : ¬fails (push c) l a) (T : Fin q → Word d n → K) :
    ∃ b : Fin l → Box d c n → K, ∀ j x,
      ∑ i, ∑ y, a i (Pi.single y (Pi.single j 1)) * expand d c n (b i) y x = T j x := by
  have inj : Function.Injective (paired c a) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hz
    by_contra hn
    apply ha
    refine ⟨Z,hn,fun i => ?_⟩
    apply LinearMap.ext
    intro b
    have e := LinearMap.congr_fun hz (Pi.single i b)
    simpa [paired,Pi.single_apply,apply_ite] using e
  let target : Dual K (Test K d n q) := {
    toFun Z := ∑ x, ∑ j, T j x * Z (Pi.single x 1) j
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by intros; simp [mul_sum,mul_left_comm] }
  obtain ⟨φ,hφ⟩ := LinearMap.dualMap_surjective_of_injective inj target
  obtain ⟨b,rfl⟩ := (Module.evalEquiv K (Fin l → Box d c n → K)).surjective φ
  refine ⟨b,fun j x => ?_⟩
  have he := LinearMap.congr_fun hφ (entry x j)
  change ∑ i, a i (push c (entry x j) (b i)) = target (entry x j) at he
  have ev : target (entry x j) = T j x := by
    simp [target,entry,Pi.single_apply,apply_ite]
  rw [← ev, ← he]
  refine sum_congr rfl fun i _ => ?_
  rw [as_sum]
  refine sum_congr rfl fun y _ => ?_
  have sym : expand d c n (b i) x y = expand d c n (b i) y x :=
    (expanded _).1 x y y x fun k => Sym2.eq_swap
  simp [push,entry,Pi.single_apply,sym]

def coords (A : Fin l → Fin q → Word d n → K) (i : Fin l) :
    Dual K (Word d n → Fin q → K) where
  toFun v := ∑ x, ∑ j, A i j x * v x j
  map_add' v w := by simp [mul_add,sum_add_distrib]
  map_smul' r v := by simp [mul_sum,mul_left_comm]

omit [Fintype K] in
private theorem coord_bijective : Function.Bijective
    (coords (K:=K) (d:=d) (n:=n) (q:=q) (l:=l)) := by
  constructor
  · intro A B h
    funext i j x
    have e := LinearMap.congr_fun (congrFun h i) (Pi.single x (Pi.single j 1))
    simpa [coords, Pi.single_apply,ite_apply] using e
  intro a
  refine ⟨fun i j x => a i (Pi.single x (Pi.single j 1)),funext fun i => ?_⟩
  apply LinearMap.ext
  intro v
  exact (as_sum (a i) v).symm

def onto (c : Bool) (A : Fin l → Fin q → Word d n → K) : Prop :=
  ∀ T : Fin q → Word d n → K, ∃ b : Fin l → Box d c n → K, ∀ j x,
    ∑ i, ∑ y, A i j y * expand d c n (b i) y x = T j x

/-- The rectangular system over any finite field is onto with failure
probability at most 4/(p^4-1) for a uniform tuple of coefficient matrices. -/
theorem rectangular (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    Nat.card {A : Fin l → Fin q → Word d n → K // ¬onto c A} *
      (Fintype.card K ^ 4-1) ≤ 4 * Nat.card (Fin l → Fin q → Word d n → K) ∧
    ∃ A : Fin l → Fin q → Word d n → K, onto c A := by
  classical
  let g := push (K:=K) (d:=d) (n:=n) (q:=q) c
  have h : ∀ Z, let t := finrank K (LinearMap.range Z)
      t * (finrank K (Fin q → K) + (finrank K (Word d n → K) - t)) + 4*t ≤
        l * finrank K (LinearMap.range (g Z)) := by
    intro Z
    simpa only [Module.finrank_pi,Word,Index,Fintype.card_fun,Fintype.card_fin] using
      local_rank hd c Z capacity threshold
  have good (A : Fin l → Fin q → Word d n → K) (ha : ¬fails g l (coords A)) : onto c A := by
    intro T
    obtain ⟨b,hb⟩ := reaches (coords A) ha T
    refine ⟨b,fun j x => ?_⟩
    simpa [coords,Pi.single_apply,ite_apply] using hb j x
  have e := Equiv.ofBijective coords (coord_bijective (K:=K) (d:=d) (n:=n) (q:=q) (l:=l))
  constructor
  · let u : {A : Fin l → Fin q → Word d n → K // ¬onto c A} → {a // fails g l a} :=
      fun A => ⟨coords A.val,by by_contra hn; exact A.property (good _ hn)⟩
    have := Module.finite_of_finite K (M:=Dual K (Word d n → Fin q → K))
    have le := Nat.card_le_card_of_injective u (by
      intro A B he
      exact Subtype.ext (coord_bijective.1 (congrArg Subtype.val he)))
    rw [Nat.card_congr e]
    exact (Nat.mul_le_mul_right _ le).trans (failure_count g l h)
  · obtain ⟨a,ha⟩ := good_exists g l h
    obtain ⟨A,rfl⟩ := coord_bijective.2 a
    exact ⟨A,good _ ha⟩

open Matrix Pencil

theorem at_prime (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) (p : ℕ) (hp : p.Prime) :
    ∃ A : Fin l → Fin q → Word d n → ℤ, good p (system (words (block d c) n) A) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,h⟩ := (rectangular (K:=ZMod p) hd c capacity threshold).2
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

/-- A single integral tuple works simultaneously at any prescribed finite
set of primes. The nonzero compression also certifies full rational rank. -/
theorem simultaneous (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ))
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∃ (A : Fin l → Fin q → Word d n → ℤ) (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ),
      (system (words (block d c) n) A * Y).det ≠ 0 ∧
      ∀ p ∈ S, good p (system (words (block d c) n) A) := by
  let V := words (block d c) n
  have ht : ∀ p ∈ insert 2 S, Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    exact hs p hp
  choose! a ha using fun p hp => at_prime hd c capacity threshold p (ht p hp)
  obtain ⟨M,⟨A,rfl⟩,hm⟩ := interpolate (linearSystem V (Fin l) (Fin q)).range _ ht
    (fun p => system V (a p)) (fun p _ => ⟨a p,rfl⟩)
  have hg (p : ℕ) (hp : p ∈ insert 2 S) : good p (system V A) := by
    unfold good
    change ∃ Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) (ZMod p),
      reduce p (linearSystem V (Fin l) (Fin q) A) * Y = 1
    rw [hm p hp]
    exact ha p hp
  obtain ⟨B,hB⟩ := hg 2 (mem_insert_self _ _)
  let Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ :=
    Matrix.of fun j i => (B j i).val
  have hY : Y.map (Int.castRingHom (ZMod 2)) = B := by ext j i; simp [Y]
  have unit : ((system V A * Y).det : ZMod 2) = 1 := by
    change Int.castRingHom (ZMod 2) (system V A * Y).det = 1
    rw [RingHom.map_det]
    change ((system V A * Y).map (Int.castRingHom (ZMod 2))).det = 1
    unfold reduce at hB
    rw [Matrix.map_mul,hY,hB,Matrix.det_one]
  refine ⟨A,Y,?_,fun p hp => hg p (mem_insert_of_mem hp)⟩
  change (system V A * Y).det ≠ 0
  intro e
  rw [e,Int.cast_zero] at unit
  exact zero_ne_one unit

end IntegralSlices.Rectangular
