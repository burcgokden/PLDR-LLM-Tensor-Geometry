module

public import SliceCore.Pair

/-! Use an arbitrary abelian group of values, so the quotient test includes
torsion. An argument just over the rationals would fail to detect an index. -/
@[expose] public section
noncomputable section
open Finset Matrix
namespace IntegralSlices

variable {I J Q O G : Type} [Fintype I] [Fintype J] [Fintype Q] [Fintype O]

def system (V : Slice O I) (A : J → Q → I → ℤ) : Matrix (Q × I) (J × O) ℤ :=
  Matrix.of fun r c => ∑ x, A c.1 r.1 x * V c.2 x r.2

omit [Fintype Q] in
theorem action_system (V : Slice O I) (A : J → Q → I → ℤ) (z : J → O → ℤ) (u : Q) (y : I) :
    action V A z u y = (system V A *ᵥ Function.uncurry z) (u,y) := by
  simp only [action, system, Matrix.mulVec, dotProduct, of_apply, Fintype.sum_prod_type,
    Function.uncurry, sum_mul, mul_sum, mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype Q] in
theorem covers_iff (V : Slice O I) :
    Covers V J Q ↔ ∃ A : J → Q → I → ℤ, Function.Surjective (system V A).mulVec := by
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A, fun T => ?_⟩
    obtain ⟨z,hz⟩ := hA (Function.curry T)
    exact ⟨Function.uncurry z, funext fun ⟨u,y⟩ => (action_system V A z _ _).symm.trans (hz u y)⟩
  · rintro ⟨A,hA⟩
    refine ⟨A, fun T => ?_⟩
    obtain ⟨z,hz⟩ := hA (Function.uncurry T)
    exact ⟨Function.curry z, fun u y => (action_system V A _ _ _).trans (congrFun hz (u,y))⟩

/-- Checking annihilators valued in all additive groups suffices for integral surjectivity. -/
theorem cokernel_test (M : Matrix I J ℤ)
    (h : ∀ (G : Type) [AddCommGroup G] (z : I → G),
      (∀ j, ∑ i, M i j • z i = 0) → ∀ i, z i = 0) :
    Function.Surjective M.mulVec := by
  classical
  let L := LinearMap.range M.mulVecLin
  let f := L.mkQ
  let z (i : I) := f (Pi.single i 1)
  have expand (v : I → ℤ) : (∑ i, v i • z i) = f v := by
    simp only [z, ← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have z0 : ∀ i, z i = 0 := by
    apply h
    intro j
    rw [expand]
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  intro v
  have mem : v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp
    (show f v = 0 by rw [← expand]; simp [z0])
  exact mem

def test [AddCommGroup G] (A : J → Q → I → ℤ) (Z : Q → I → G) (x y : I) (j : J) : G :=
  ∑ u, A j u x • Z u y

/-- For a symmetric family the columns test the diagonal and the two orientations
of every off-diagonal pair. -/
theorem block_solve {d : ℕ} {c : Bool} (A : J → Q → Index d → ℤ)
    (h : ∀ (G : Type) [AddCommGroup G] (Z : Q → Index d → G),
      (∀ x, (c = true → x ≠ 0) → test A Z x x = 0) →
      (∀ x y, x ≠ y → test A Z x y + test A Z y x = 0) →
      ∀ u y, Z u y = 0) (T : Q → Index d → ℤ) :
    ∃ z : J → Slot d c → ℤ, ∀ u y, action (block d c) A z u y = T u y := by
  classical
  suffices Function.Surjective (system (block d c) A).mulVec by
    obtain ⟨z,hz⟩ := this (Function.uncurry T)
    exact ⟨Function.curry z,fun u y => (action_system _ A _ _ _).trans (congrFun hz (u,y))⟩
  apply cokernel_test
  intro G _ z hz
  have hs (j : J) (b : Slot d c) :
      ∑ u, ∑ y, (∑ x, A j u x * (if s(x,y) = b.val then 1 else 0)) • z (u,y) = 0 := by
    simpa only [system, Matrix.of_apply, Fintype.sum_prod_type, block] using hz (j,b)
  have hd (x : Index d) (e : c = true → x ≠ 0) : test A (Function.curry z) x x = 0 := by
    let b : Slot d c := ⟨s(x,x), fun he => e he.1 (by simpa [Sym2.eq_iff] using he.2)⟩
    funext j
    simpa [test, Function.curry, b, Sym2.eq_iff, mul_ite, ite_smul, and_iff_left_iff_imp,
      ite_and] using hs j b
  have ho (x y : Index d) (e : x ≠ y) :
      test A (Function.curry z) x y + test A (Function.curry z) y x = 0 := by
    let b : Slot d c := ⟨s(x,y), by
      intro he
      have hh : x = 0 ∧ y = 0 := by simpa [Sym2.eq_iff] using he.2
      exact e (hh.1.trans hh.2.symm)⟩
    have k (i a : Index d) (w : ℤ) :
        w * (if s(i,a) = b.val then 1 else 0) =
         (if i = x then if a = y then w else 0 else 0) +
         (if i = y then if a = x then w else 0 else 0) := by
      simp only [b, Sym2.eq_iff]
      split_ifs <;> grind
    funext j
    simpa [test, Function.curry, k, sum_add_distrib, add_smul, ite_smul] using hs j b
  exact fun ⟨u,y⟩ => h G (Function.curry z) hd ho u y

theorem block_test {d : ℕ} {c : Bool} (A : J → Q → Index d → ℤ)
    (h : ∀ (G : Type) [AddCommGroup G] (Z : Q → Index d → G),
      (∀ x, (c = true → x ≠ 0) → test A Z x x = 0) →
      (∀ x y, x ≠ y → test A Z x y + test A Z y x = 0) →
      ∀ u y, Z u y = 0) : Covers (block d c) J Q := by
  exact ⟨A,block_solve A h⟩

end IntegralSlices
