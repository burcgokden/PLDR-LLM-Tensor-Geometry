module

public import SliceCore.Regions

/-! From one nonzero compressed determinant, only its prime divisors need testing. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def minorTest (M : Matrix I J ℤ) : Prop :=
  ∃ B : Matrix J I ℤ, (M*B).det ≠ 0 ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ (M*B).det.natAbs →
      ∃ Y : Matrix J I (ZMod p), M.map (Int.castRingHom (ZMod p)) * Y = 1

theorem finite_local (M : Matrix I J ℤ) :
    minorTest M ↔ ∃ Y : Matrix J I ℤ, M * Y = 1 := by
  constructor
  · rintro ⟨B,hB,h⟩
    apply (local_global M).mpr
    intro p hp
    by_cases hdiv : p ∣ (M*B).det.natAbs
    · exact h p hp hdiv
    have : Fact p.Prime := ⟨hp⟩
    let φ := Int.castRingHom (ZMod p)
    have hn : ((M.map φ)*(B.map φ)).det ≠ 0 := by
      rw [← Matrix.map_mul]
      change (φ.mapMatrix (M*B)).det ≠ 0
      rw [← RingHom.map_det]
      intro hz
      have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (M*B).det p).mp hz
      exact hdiv (by simpa using Int.natAbs_dvd_natAbs.mpr h₀)
    exact ⟨B.map φ * ((M.map φ)*(B.map φ))⁻¹, by
      rw [← Matrix.mul_assoc]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)⟩
  · rintro ⟨Y,hY⟩
    exact ⟨Y,by rw [hY,Matrix.det_one]; decide,fun p hp _ => (local_global M).mp ⟨Y,hY⟩ p hp⟩

theorem test_iff (d N m : ℕ) (c : Bool) :
    (∃ A : Fin m → (Fin N → Index d) → (Fin N → Index d) → ℤ,
      minorTest (system (words (block d c) N) A)) ↔ IntegralRecovery d c N m := by
  rw [rings_iff,Realizes,covers_iff]
  exact exists_congr fun _ =>
    (finite_local _).trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

end IntegralSlices
