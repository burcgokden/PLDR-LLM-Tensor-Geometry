module

public import SliceCore.Recover

/-! A fixed integer system has a right inverse if and only if its reduction
has a right inverse at every prime. The integer coefficient family must be
chosen before quantifying over the prime. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def multiples (M : Matrix I J ℤ) : Ideal ℤ where
  carrier := {a | ∃ X : Matrix J I ℤ, M * X = a • (1 : Matrix I I ℤ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨X,hX⟩ ⟨Y,hY⟩
    exact ⟨X+Y, by rw [Matrix.mul_add,hX,hY,add_smul]⟩
  smul_mem' := by
    rintro a b ⟨X,hX⟩
    exact ⟨a • X, by rw [Matrix.mul_smul,hX,smul_smul]; rfl⟩

theorem local_global (M : Matrix I J ℤ) :
    (∃ Y : Matrix J I ℤ, M * Y = 1) ↔
      ∀ p : ℕ, Nat.Prime p → ∃ Y : Matrix J I (ZMod p), M.map (Int.castRingHom (ZMod p)) * Y = 1 := by
  constructor
  · rintro ⟨Y,hY⟩ p _
    refine ⟨Y.map (Int.castRingHom (ZMod p)),?_⟩
    rw [← Matrix.map_mul,hY]
    exact Matrix.map_one _ (by simp) (by simp)
  intro h
  let a := Submodule.IsPrincipal.generator (multiples M)
  suffices a ∣ 1 by
    have h1 : 1 ∈ multiples M := (Submodule.IsPrincipal.mem_iff_generator_dvd _).mpr this
    obtain ⟨Y,hY⟩ := h1
    exact ⟨Y,by simpa using hY⟩
  by_contra e
  have ne : a.natAbs ≠ 1 := by
    intro eq
    exact e (Int.natAbs_dvd_natAbs.mp (by rw [eq]; exact one_dvd _))
  obtain ⟨p,hp,ha⟩ := Nat.exists_prime_and_dvd ne
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Y,hY⟩ := h p hp
  let B : Matrix J I ℤ := Matrix.of fun j i => (Y j i).val
  have hB : B.map (Int.castRingHom (ZMod p)) = Y := by
    ext j i
    simp [B]
  have unit : ((M*B).det : ZMod p) = 1 := by
    change Int.castRingHom (ZMod p) (M*B).det = 1
    rw [RingHom.map_det]
    change ((M*B).map (Int.castRingHom (ZMod p))).det = 1
    rw [Matrix.map_mul,hB,hY,Matrix.det_one]
  have mem : (M*B).det ∈ multiples M :=
    ⟨B * (M*B).adjugate,by rw [← Matrix.mul_assoc,Matrix.mul_adjugate]⟩
  have div : a ∣ (M*B).det := (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp mem
  have dv : (p : ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using ha)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dv.trans div)
  exact one_ne_zero (unit.symm.trans zero)

variable {d N m : ℕ} {c : Bool}

def PrimeCover (d : ℕ) (c : Bool) (N m : ℕ) : Prop :=
  let I := Fin N → Index d
  ∃ A : Fin m → I → I → ℤ, ∀ p : ℕ, Nat.Prime p →
    ∃ Y : Matrix (Fin m × (Fin N → Slot d c)) (I × I) (ZMod p),
      (system (words (block d c) N) A).map (Int.castRingHom (ZMod p)) * Y = 1

theorem prime_iff : PrimeCover d c N m ↔ Realizes d c N m := by
  rw [Realizes,covers_iff]
  exact exists_congr fun _ =>
    (local_global _).symm.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

theorem rings_iff : IntegralRecovery d c N m ↔ Realizes d c N m := by
  refine ⟨?_,Realizes.rings⟩
  rintro ⟨A,L,h⟩
  rw [Realizes,covers_iff]
  refine ⟨fun j => A j,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ?_⟩
  refine ⟨Matrix.of fun i j => L i.1 i.2 j,?_⟩
  ext ⟨x,y⟩ a
  simpa [Matrix.sum_apply,Matrix.mul_apply,flat,Fintype.sum_prod_type,system,
    Matrix.one_apply,mul_ite,ite_mul,Matrix.map_apply] using
    congrArg (fun M => M (x,y) a) (h ℤ)

end IntegralSlices
