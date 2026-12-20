module
public import Proofs.Expansion
public import SliceCore.RestrictedImage

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

open IntegralSlices.RestrictedImage

omit [Fintype B] [Fintype I] in
def part (U : Submodule K (A → K)) (p : I → B → A) (i : I) : U →ₗ[K] (B → K) where
  toFun u b := u.val (p i b)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Fintype C] in
lemma blocks (F : Tensor K C B L) (U : Submodule K (A → K)) (V : Submodule K (D → K))
    (p : I → B → A) (q : I → L → D) (hp : ∀ a, ∃ i b, p i b = a)
    (hq : ∀ a, ∃ i b, q i b = a)
    (h : ∀ u : U, ∀ c, ∃ v : V, ∀ i, part V q i v = F c *ᵥ part U p i u) :
    gamma F * finrank K U ≤ (finrank K V:ℝ) := by
  let key := Fintype.equivFin I
  have hU := split_dim (part U p) key key.injective (by
    intro u hu
    ext a
    obtain ⟨i,b,rfl⟩ := hp a
    exact congrFun (hu i) b)
  have hV := split_dim (part V q) key key.injective (by
    intro v hv
    ext a
    obtain ⟨i,b,rfl⟩ := hq a
    exact congrFun (hv i) b)
  rw [← hU,← hV,Nat.cast_sum,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun i _ => (expands _ _).trans (Nat.cast_le.mpr (Submodule.finrank_mono ?_))
  apply out_le
  rintro c _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv⟩ := h u c
  refine ⟨v,?_,hv i⟩
  intro j hj
  rw [hv,hu j hj,mulVec_zero]

omit [Fintype A] [Fintype C] in
theorem tensor_lower [Nonempty B] [Nonempty D] (F : Tensor K A B L) (G : Tensor K C D J) :
    gamma F * gamma G ≤ gamma (tensor F G) := by
  refine lower _ fun U => ?_
  let X : Tensor K A (B × D) (L × D) := fun a => F a ⊗ₖ (1 : Matrix D D K)
  let Y : Tensor K C (L × D) (L × J) := fun c => (1 : Matrix L L K) ⊗ₖ G c
  let V := outputs X U
  let W := outputs (tensor F G) U
  have hw : outputs Y V ≤ W := by
    refine iSup_le fun c => ?_
    unfold V outputs
    rw [Submodule.map_iSup]
    refine iSup_le fun a => ?_
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
    have he : Y c * X a = tensor F G (a,c) := by
      unfold X Y tensor
      rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rw [he]
    exact out_mem _ _ hu
  have h1 : gamma F * finrank K U ≤ (finrank K V:ℝ) := by
    refine blocks F U V (fun j i => (i,j)) (fun j i => (i,j))
      (fun z => ⟨z.2,z.1,rfl⟩) (fun z => ⟨z.2,z.1,rfl⟩) ?_
    intro u a
    refine ⟨⟨_,out_mem X a u.property⟩,?_⟩
    intro i
    funext l
    simp [part,X,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]
  have h2 : gamma G * finrank K V ≤ (finrank K W:ℝ) := by
    refine blocks G V W Prod.mk Prod.mk (fun z => ⟨z.1,z.2,rfl⟩) (fun z => ⟨z.1,z.2,rfl⟩) ?_
    intro u c
    refine ⟨⟨_,hw (out_mem Y c u.property)⟩,?_⟩
    intro i
    funext j
    simp [part,Y,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  rw [mul_comm (gamma F),mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (gamma_nonneg G)).trans h2

lemma probe_tensor (F : Tensor K A B L) (G : Tensor K C D J) (X : Matrix B I K)
    (Y : Matrix D T K) :
    (probe (tensor F G) (X ⊗ₖ Y)).rank = (probe F X).rank * (probe G Y).rank := by
  let e := Equiv.prodProdProdComm A C I T
  have he : probe (tensor F G) (X ⊗ₖ Y) =
      (probe F X ⊗ₖ probe G Y).submatrix (Equiv.refl _) e := by
    ext i j
    change ((F j.1.1 ⊗ₖ G j.1.2) * (X ⊗ₖ Y)) i j.2 = _
    rw [← mul_kronecker_mul];rfl
  rw [he,rank_submatrix,rank_tensor]

theorem gamma_tensor [Nonempty B] [Nonempty D] (F : Tensor K A B L) (G : Tensor K C D J) :
    gamma (tensor F G) = gamma F * gamma G := by
  apply le_antisymm _ (tensor_lower F G)
  obtain ⟨_,X,hx,ex⟩ := gamma_matrix F
  obtain ⟨_,Y,hy,ey⟩ := gamma_matrix G
  have h := probe_bound (tensor F G) (X ⊗ₖ Y)
  rw [probe_tensor,rank_tensor,Nat.cast_mul,Nat.cast_mul] at h
  rw [ex,ey,div_mul_div_comm]
  exact (le_div_iff₀ (by positivity)).mpr h

end BilinearRates
