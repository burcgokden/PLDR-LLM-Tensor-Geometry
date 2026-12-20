module
public import Mathlib

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

theorem columns (M : Matrix I J K) {r : ℕ} (h : M.rank = r) :
    ∃ e : Fin r ↪ J, (M.submatrix id e).rank = r ∧
      ∃ N : Matrix (Fin r) J K, M = M.submatrix id e * N := by
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' K M.col
  let : Fintype κ := Fintype.ofInjective a ha
  let P := M.submatrix id a
  have hp : P.rank = M.rank := congrArg (fun s : Submodule K (I → K) => finrank K s) hs
  have he : Fintype.card κ = r := by
    have hl : LinearIndependent K Pᵀ.row := hi
    rw [← hl.rank_matrix,rank_transpose,hp,h]
  let e := (Fintype.equivFinOfCardEq he).symm
  let u : Fin r ↪ J := e.toEmbedding.trans ⟨a,ha⟩
  let Q := M.submatrix id u
  have eq : Submodule.span K (Set.range Q.col) = Submodule.span K (Set.range M.col) := by
    change Submodule.span K (Set.range ((M.col ∘ a) ∘ e)) = _
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,hs]
  refine ⟨u,(congrArg (fun s : Submodule K (I → K) => finrank K s) eq).trans h,?_⟩
  have exists_pre (j : J) : M.col j ∈ LinearMap.range Q.mulVecLin := by
    rw [range_mulVecLin,eq]
    exact Submodule.subset_span ⟨j,rfl⟩
  choose f hf using exists_pre
  refine ⟨Matrix.of fun i j => f j i,?_⟩
  ext i j
  exact congrFun (hf j).symm i

theorem factor (M : Matrix I J K) {r : ℕ} (h : M.rank = r) :
    ∃ X : Matrix I (Fin r) K, ∃ Y : Matrix (Fin r) J K, M = X * Y := by
  obtain ⟨e,_,N,hn⟩ := columns M h
  exact ⟨_,N,hn⟩

theorem pivot (M : Matrix I J K) {r : ℕ} (h : M.rank = r) :
    ∃ i : Fin r ↪ I, ∃ j : Fin r ↪ J, IsUnit (M.submatrix i j) := by
  obtain ⟨j,hj,_⟩ := columns M h
  obtain ⟨i,hi,_⟩ := columns (M.submatrix id j)ᵀ ((rank_transpose _).trans hj)
  refine ⟨i,j,mulVec_injective_iff_isUnit.mp ?_⟩
  apply (LinearMap.injective_iff_surjective (f:=(M.submatrix i j).mulVecLin)).mpr
  apply mulVec_surjective_iff_rank_eq_card.mpr
  rw [← rank_transpose,Fintype.card_fin]
  exact hi

theorem rank_tensor (M : Matrix I J K) (N : Matrix A B K) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  apply le_antisymm
  · obtain ⟨X,Y,h⟩ := factor M rfl
    obtain ⟨X',Y',h'⟩ := factor N rfl
    calc
      _ = ((X ⊗ₖ X') * (Y ⊗ₖ Y')).rank := by rw [← mul_kronecker_mul,← h,← h']
      _ ≤ _ := (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
  · obtain ⟨i,j,hm⟩ := pivot M rfl
    obtain ⟨u,v,hn⟩ := pivot N rfl
    let P := M.submatrix i j
    let Q := N.submatrix u v
    have hi : (P⁻¹ ⊗ₖ Q⁻¹) * (P ⊗ₖ Q) = 1 := by
      rw [← mul_kronecker_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hm),
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hn),one_kronecker_one]
    have hh := rank_mul_le_right (P⁻¹ ⊗ₖ Q⁻¹) (P ⊗ₖ Q)
    rw [hi,rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
    exact hh.trans ((M ⊗ₖ N).rank_submatrix_le (Prod.map i u) (Prod.map j v))

theorem rank_pos (M : Matrix I J K) (h : M ≠ 0) : 0 < M.rank := by
  by_contra! hh
  obtain ⟨X,Y,e⟩ := factor M (Nat.eq_zero_of_le_zero hh)
  apply h
  rw [e]
  ext
  simp [Matrix.mul_apply]

end BilinearRates
