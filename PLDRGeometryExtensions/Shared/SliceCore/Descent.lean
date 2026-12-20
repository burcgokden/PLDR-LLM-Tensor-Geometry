module
public import SliceCore.Incidence

/-! Descent for a rectangular pencil. A persistent chain of left
annihilators would give an eigenvector and hence a bad point of the
pencil over an algebraically closed field. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Incidence
open Module Submodule Finset Matrix RestrictedImage Rectangular Pencil

section Filtration
variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (A B : V →ₗ[K] U)

def level : ℕ → Submodule K V
  | 0 => ⊤
  | n+1 => (level n |>.map B).comap A

theorem falling (n : ℕ) : level A B (n+1) ≤ level A B n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact comap_mono (map_mono ih)

theorem start {n : ℕ} (x : Fin (n+1) → V)
    (h : ∀ i : Fin n, A (x i.castSucc) = B (x i.succ)) : x 0 ∈ level A B n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    have e := ih (fun i => x i.succ) (fun i => h i.succ)
    exact ⟨x (Fin.succ 0),e,(h 0).symm⟩

variable [FiniteDimensional K V] [IsAlgClosed K]

theorem stationary (hb : Function.Injective B)
    (h : ∀ (t : K) (x : V), A x = t • B x → x = 0)
    (S : Submodule K V) (hs : S = (S.map B).comap A) : S = ⊥ := by
  by_contra hn
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  have solve (x : S) : ∃ y : S, B y.val = A x.val := by
    have hx : x.val ∈ (S.map B).comap A := hs ▸ x.property
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨⟨y,hy⟩,he⟩
  choose f hf using solve
  let T : Module.End K S := {
    toFun := f
    map_add' x y := by
      apply Subtype.ext
      apply hb
      simp [hf]
    map_smul' c x := by
      apply Subtype.ext
      apply hb
      simp [hf] }
  obtain ⟨t,ht⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
  have e := hf x
  change B (T x).val = _ at e
  rw [hx.apply_eq_smul,Submodule.coe_smul_of_tower,map_smul] at e
  exact hx.2 (Subtype.ext (h t _ e.symm))

theorem terminates (hb : Function.Injective B)
    (h : ∀ (t : K) (x : V), A x = t • B x → x = 0) :
    ∃ n, level A B n = ⊥ := by
  classical
  have ex : ∃ k, ∃ n, finrank K (level A B n) = k := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec ex
  have le : finrank K (level A B n) ≤ finrank K (level A B (n+1)) := by
    rw [hn]
    exact Nat.find_min' ex ⟨_,rfl⟩
  exact ⟨n,stationary A B hb h _
    (Submodule.eq_of_le_of_finrank_eq (falling A B n)
      (le_antisymm (finrank_mono (falling A B n)) le)).symm⟩

end Filtration

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

omit [Fintype J] in
theorem chain_eval (A B : Matrix I J K) (n : ℕ) (x : Fin (n+1) × I → K)
    (k : Fin n) (j : J) :
    (x ᵥ* chain A B n) (k,j) =
      ((fun i => x (k.castSucc,i)) ᵥ* A) j + ((fun i => x (k.succ,i)) ᵥ* B) j := by
  simp [vecMul,dotProduct,chain,Fintype.sum_prod_type,mul_add,sum_add_distrib,mul_ite]

theorem inject {A : Matrix I J K} (h : Function.Surjective A.mulVec) :
    Function.Injective A.vecMulLinear := by
  classical
  obtain ⟨Y,hY⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  intro x y e
  change x ᵥ* A = y ᵥ* A at e
  simpa [vecMul_vecMul,hY] using congrArg (fun u => u ᵥ* Y) e

theorem chain_full [IsAlgClosed K] (A B : Matrix I J K)
    (hb : Function.Surjective B.mulVec) (h : ∀ t : K, Function.Surjective (A + t • B).mulVec) :
    ∃ n : ℕ, Function.Surjective (chain A B n).mulVec := by
  have bi := inject hb
  have lin : ∀ t : K, ∀ x, (-A.vecMulLinear) x = t • B.vecMulLinear x → x = 0 := by
    intro t x he
    apply inject (h t)
    rw [map_zero]
    change x ᵥ* (A + t • B) = 0
    rw [vecMul_add,vecMul_smul,← show -(x ᵥ* A) = t • (x ᵥ* B) from he,add_neg_cancel]
  obtain ⟨n,hz⟩ := terminates _ _ bi lin
  refine ⟨n, LinearIndependent.mulVec_surjective (Matrix.vecMul_injective_iff.mp ?_)⟩
  change Function.Injective (chain A B n).vecMulLinear
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  let u (k : Fin (n+1)) (i : I) := x (k,i)
  have step (k : Fin n) : (-A.vecMulLinear) (u k.castSucc) = B.vecMulLinear (u k.succ) := by
    have e : A.vecMulLinear (u k.castSucc) + B.vecMulLinear (u k.succ) = 0 := by
      funext j
      exact (chain_eval A B n x k j).symm.trans (congrFun hx _)
    exact neg_eq_of_add_eq_zero_right e
  have first := start _ _ u step
  rw [hz,Submodule.mem_bot] at first
  have all (k : Fin (n+1)) : u k = 0 := by
    induction k using Fin.induction with
    | zero => exact first
    | succ k ih => apply bi; rw [← step,ih,map_zero,map_zero]
  funext ⟨k,i⟩
  exact congrFun (all k) i

end IntegralSlices.Incidence
