module

public import SliceCore.Triple

/-! Adding free coordinates to a slice system, with an integral cokernel test. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Matrix Finset
variable {d : ℕ} {J Q B : Type} [Fintype J] [Fintype Q] [Fintype B]

theorem augment (A : J → Q → Index d → ℤ) (D : B → Q → Index d → ℤ)
    (h : ∀ (G : Type) [AddCommGroup G] (Z : Q → Index d → G),
      (∀ x, x ≠ 0 → test A Z x x = 0) →
      (∀ x y, x ≠ y → test A Z x y + test A Z y x = 0) →
      (∀ b, ∑ u, ∑ y, D b u y • Z u y = 0) →
      ∀ u y, Z u y = 0) (T : Q → Index d → ℤ) :
    ∃ (z : J → Slot d true → ℤ) (v : B → ℤ), ∀ u y,
      action (block d true) A z u y = T u y + ∑ b, D b u y * v b := by
  classical
  let M : Matrix (Q × Index d) (J × Slot d true ⊕ B) ℤ :=
    Matrix.of fun i j => Sum.elim (system (block d true) A i) (fun b => D b i.1 i.2) j
  suffices Function.Surjective M.mulVec by
    obtain ⟨v,hv⟩ := this (Function.uncurry T)
    refine ⟨fun j b => v (.inl (j,b)),fun b => -v (.inr b),fun u y => ?_⟩
    rw [action_system]
    have e := congrFun hv (u,y)
    simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, of_apply,
      Sum.elim_inl, Sum.elim_inr, Function.uncurry] at e ⊢
    rw [← e]
    simp
  apply cokernel_test
  intro G _ z hz
  let c := true
  have hs (j : J) (b : Slot d c) :
      ∑ u, ∑ y, (∑ x, A j u x * (if s(x,y) = b.val then 1 else 0)) • z (u,y) = 0 := by
    simpa only [M,Sum.elim_inl,system, Matrix.of_apply, Fintype.sum_prod_type, block] using hz (.inl (j,b))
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

  have hh (b : B) : ∑ u, ∑ y, D b u y • z (u,y) = 0 := by
    simpa only [M,of_apply,Sum.elim_inr,Fintype.sum_prod_type] using hz (.inr b)
  exact fun ⟨u,y⟩ => h G (Function.curry z) (fun x h0 => hd x (fun _ => h0)) ho hh u y

omit [Fintype J] in
theorem place {I : Type} [DecidableEq I]
    (e : J ≃ I) (x y z : J) (a b c : I)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ t : J ≃ I, t x = a ∧ t y = b ∧ t z = c := by
  let p := e.trans (Equiv.swap (e x) a)
  have px : p x = a := Equiv.swap_apply_left _ _
  let q := p.trans (Equiv.swap (p y) b)
  have qx : q x = a := by
    change Equiv.swap (p y) b (p x) = a
    rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne hxy) (px.symm ▸ hab),px]
  have qy : q y = b := Equiv.swap_apply_left _ _
  refine ⟨q.trans (Equiv.swap (q z) c),?_,?_,Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (q z) c (q x) = a
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne hxz) (qx.symm ▸ hac),qx]
  · change Equiv.swap (q z) c (q y) = b
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne hyz) (qy.symm ▸ hbc),qy]

end IntegralSlices
