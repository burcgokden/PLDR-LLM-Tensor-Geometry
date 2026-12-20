module
public import SliceCore.Specialize

/-! The tight split for the ordinary fourth power at width eight.
A constant lower bound on the excess rank is enough when the number
of rank strata is smaller than one quarter of the field-size power. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Incidence
open Module Matrix Finset RestrictedImage Rectangular Pencil

section
variable {K V W : Type} [Field K] [Fintype K]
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

private theorem uniform_count (b : ℕ)
    (h : ∀ Z, Z ≠ 0 → let t := finrank K (LinearMap.range Z)
      t * (finrank K W + (finrank K V - t)) + b ≤ l * finrank K (LinearMap.range (g Z)))
    (t : ℕ) (ht0 : 0 < t) (ht : t ≤ finrank K V) :
    Nat.card (Witness g l t) * (Fintype.card K)^b ≤ 4 * Nat.card (Fin l → Dual K Y) := by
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
      have H := h Z.val (by
        intro he
        have ht' := Z.property
        rw [he,LinearMap.range_zero,finrank_bot] at ht'
        omega)
      simp only [Z.property] at H
      exact H
    _ = Nat.card (Stratum K V W t) * Nat.card (Fin l → Dual K Y) := by
      simp
    _ ≤ 4 * p^e * Nat.card (Fin l → Dual K Y) :=
      Nat.mul_le_mul_right _ (rank_bound t ht)
    _ = _ := by ring

private theorem uniform_good (b : ℕ) (cap : 4 * finrank K V < 2^b)
    (h : ∀ Z, Z ≠ 0 → let t := finrank K (LinearMap.range Z)
      t * (finrank K W + (finrank K V - t)) + b ≤ l * finrank K (LinearMap.range (g Z))) :
    ∃ a, ¬fails g l a := by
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
  have sum_le : Nat.card B * Fintype.card K ^ b ≤
      finrank K V * (4 * Nat.card (Fin l → Dual K Y)) := by
    apply (Nat.mul_le_mul_right _ le).trans
    rw [sum_mul]
    exact (sum_le_sum (s:=univ) fun (i : Fin (finrank K V)) _ =>
      uniform_count g l b h (i.val+1) (by omega) i.isLt).trans (by simp)
  by_contra! bad
  unfold B at sum_le
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv bad)] at sum_le
  have pos : 0 < Nat.card (Fin l → Dual K Y) := Nat.card_pos
  have lt := Nat.mul_lt_mul_of_pos_right
    (cap.trans_le (Nat.pow_le_pow_left (show 2 ≤ Fintype.card K from Fintype.one_lt_card) b)) pos
  exact lt.not_ge (by linarith)

end

variable {K : Type} [Field K]

private theorem eight_arithmetic {z u a e : ℝ} (hz : 1 ≤ z) (hu : 0 ≤ u)
    (hs : z + u = 512) (he : a + e = 46656)
    (h : e ≤ 46656 * psi (8/9) (u/512)) :
    z * (911 + u) + 12 ≤ 10 * a := by
  rw [show z = 512-u by linarith] at hz ⊢
  unfold psi at h
  nlinarith [mul_nonneg hu (show 0 ≤ 511-u by linarith)]

theorem eight_gap (Z : Test K 6 3 911) (hz : Z ≠ 0) :
    let t := finrank K (LinearMap.range Z)
    t * (911 + (512-t)) + 12 ≤ 10 * finrank K (LinearMap.range (push false Z)) := by
  intro t
  have ht : 1 ≤ t := Nat.pos_of_ne_zero (fun h =>
    hz (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)))
  let u := finrank K (LinearMap.ker Z)
  have hs : t + u = 512 := by
    simpa [Word,Index,Module.finrank_pi_fintype] using Z.finrank_range_add_finrank_ker
  have he : finrank K (LinearMap.range (push false Z)) +
      finrank K (LinearMap.ker (push false Z)) = 46656 := by
    apply (push false Z).finrank_range_add_finrank_ker.trans
    simp only [Box,slots,Module.finrank_pi,Fintype.card_fun,Fintype.card_fin]
    decide +kernel
  have eq := kernel_bound (by decide : 1 ≤ 6) false Z
  have hh : (finrank K (LinearMap.ker (push false Z)) : ℝ) ≤ 46656 * psi (8/9) ((u : ℝ)/512) := by
    norm_num [weight,count] at eq
    convert eq using 3
  rw [show 512-t = u by omega]
  exact_mod_cast eight_arithmetic (z:=(t:ℝ))
    (a:=(finrank K (LinearMap.range (push false Z)):ℝ)) (by exact_mod_cast ht) (by positivity)
    (by exact_mod_cast hs) (by exact_mod_cast he) hh

private theorem eight_onto [Fintype K] :
    ∃ A : Fin 10 → Fin 911 → Word 6 3 → K, onto false A := by
  let g := push (K:=K) (d:=6) (n:=3) (q:=911) false
  obtain ⟨a,ha⟩ := uniform_good g 10 12 (by norm_num [Word,Index,Module.finrank_pi_fintype])
    (fun Z h => by simpa [Word,Index,Module.finrank_pi_fintype] using eight_gap Z h)
  let A (i : Fin 10) (j : Fin 911) (u : Word 6 3) := a i (Pi.single u (Pi.single j 1))
  exact ⟨A,fun T => reaches a ha T⟩

private theorem eight_local (p : ℕ) (hp : p.Prime) :
    ∃ A : Fin 10 → Fin 911 → Word 6 3 → ℤ, good p (system (words (block 6 false) 3) A) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,h⟩ := eight_onto (K:=ZMod p)
  let a : Fin 10 → Fin 911 → Word 6 3 → ℤ := fun i j x => (A i j x).val
  refine ⟨a,Matrix.mulVec_surjective_iff_exists_right_inverse.mp ?_⟩
  rw [reduce,← build_int,build_map]
  simpa [a] using onto_build false A h

theorem eight_rect : Rect (words (block 6 false) 3) 10 911 := by
  apply Certificate.covers
  apply certified_of_rank false _ eight_local
  intro L _ _ Z hz
  have h := eight_gap Z hz
  exact (Nat.add_le_add_left (by decide : 2 ≤ 12) _).trans h

theorem combine {d i j m k q : ℕ} {c : Bool}
    (a : Rect (words (block d c) i) m k)
    (b : Rect (words (block d c) j) k q) :
    Rect (words (block d c) (i+j)) m q := by
  apply Covers.relabel (a.compose b) (Fin.appendEquiv i j) (Fin.appendEquiv i j)
  intro o x y
  simp [words,joined,Fin.prod_univ_add,Fin.appendEquiv]

theorem eight_four : Realizes 6 false 4 (ceiling 6 false 4) := by
  have b : Rect (words (block 6 false) 1) 911 (911*(6+3)/2) := by
    have e := ordinary_growth (d:=6) (m:=911) (by decide)
    exact e.step (Rect.zeroPower (block 6 false) _)
  rw [show ceiling 6 false 4 = 10 by decide +kernel]
  exact (combine eight_rect b).realize (by decide +kernel)

end IntegralSlices.Incidence
