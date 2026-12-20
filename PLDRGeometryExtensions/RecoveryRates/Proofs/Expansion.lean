module
public import Proofs.RateDefs

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype B] [Fintype C] [Fintype D] [Fintype T]

lemma out_mem (F : Tensor K A B L) {U : Submodule K (B → K)} (a : A)
    {u : B → K} (h : u ∈ U) : F a *ᵥ u ∈ outputs F U :=
  (le_iSup (fun i => U.map (F i).mulVecLin) a : _ ≤ outputs F U) ⟨u,h,rfl⟩

lemma out_le (F : Tensor K A B L) {U : Submodule K (B → K)} {W : Submodule K (L → K)}
    (h : ∀ a u, u ∈ U → F a *ᵥ u ∈ W) : outputs F U ≤ W := by
  refine iSup_le fun a => ?_
  rintro _ ⟨u,hu,rfl⟩
  exact h a u hu

def possible (b l : ℕ) : Set ℝ := (fun p : ℕ × ℕ => (p.1:ℝ)/p.2) ''
  (Set.Iic l ×ˢ Set.Iic b)

lemma possible_finite (b l : ℕ) : (possible b l).Finite :=
  ((Set.finite_Iic _).prod (Set.finite_Iic _)).image _

variable [Fintype L]

lemma ratios_subset (F : Tensor K A B L) :
    ratios F ⊆ possible (Fintype.card B) (Fintype.card L) := by
  rintro _ ⟨U,_,rfl⟩
  exact ⟨(finrank K (outputs F U),finrank K U),⟨by simpa using (outputs F U).finrank_le,
    by simpa using U.finrank_le⟩,rfl⟩

lemma gamma_mem [Nonempty B] (F : Tensor K A B L) : gamma F ∈ ratios F := by
  have hn : (ratios F).Nonempty :=
    ⟨_,⊤,by simp [Fintype.card_pos],rfl⟩
  have hf := (possible_finite _ _).subset (ratios_subset F)
  obtain ⟨x,hx,h⟩ := hf.toFinset.exists_min_image id (by simpa using hn)
  simp only [hf.mem_toFinset,id_eq] at hx h
  rw [gamma,(show IsLeast (ratios F) x from ⟨hx,fun _ hu => h _ hu⟩).csInf_eq]
  exact hx

lemma gamma_nonneg [Nonempty B] (F : Tensor K A B L) : 0 ≤ gamma F := by
  obtain ⟨U,_,h⟩ := gamma_mem F
  rw [h];positivity

lemma gamma_le (F : Tensor K A B L) (U : Submodule K (B → K)) (hu : 0 < finrank K U) :
    gamma F ≤ (finrank K (outputs F U):ℝ) / finrank K U :=
  csInf_le ((possible_finite _ _).subset (ratios_subset F)).bddBelow ⟨U,hu,rfl⟩

lemma expands (F : Tensor K A B L) (U : Submodule K (B → K)) :
    gamma F * finrank K U ≤ (finrank K (outputs F U):ℝ) := by
  rcases (Nat.zero_le (finrank K U)).eq_or_lt with h|h
  · simp [← h]
  exact (le_div_iff₀ (by positivity)).mp (gamma_le F U h)

lemma lower [Nonempty B] (F : Tensor K A B L) {r : ℝ}
    (h : ∀ U : Submodule K (B → K), r * finrank K U ≤ (finrank K (outputs F U):ℝ)) :
    r ≤ gamma F := by
  obtain ⟨U,hu,e⟩ := gamma_mem F
  rw [e]
  exact (le_div_iff₀ (by positivity)).mpr (h U)

def probe {R : Type} [CommRing R] (F : Tensor R A B L) (X : Matrix B J R) :
    Matrix L (A × J) R := Matrix.of fun l i => (F i.1 * X) l i.2

omit [Fintype L] in
lemma probe_span (F : Tensor K A B L) (X : Matrix B J K) :
    Submodule.span K (Set.range (probe F X).col) = outputs F (LinearMap.range X.mulVecLin) := by
  have hx (a : A) : Submodule.span K (Set.range (F a * X).col) =
      (LinearMap.range X.mulVecLin).map (F a).mulVecLin := by
    rw [← range_mulVecLin,mulVecLin_mul,LinearMap.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,j⟩,rfl⟩
    apply (le_iSup (fun i => (LinearMap.range X.mulVecLin).map (F i).mulVecLin) a :
      _ ≤ outputs F (LinearMap.range X.mulVecLin))
    rw [← hx]
    exact Submodule.subset_span ⟨j,rfl⟩
  · refine iSup_le fun a => ?_
    rw [← hx]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨(a,j),rfl⟩

lemma probe_bound (F : Tensor K A B L) (X : Matrix B J K) :
    gamma F * X.rank ≤ ((probe F X).rank:ℝ) := by
  have h := expands F (LinearMap.range X.mulVecLin)
  rw [← probe_span,finrank_span_range_col,finrank_range_mulVecLin] at h
  exact h

lemma matrix_for (U : Submodule K (B → K)) :
    ∃ X : Matrix B (Fin (finrank K U)) K, LinearMap.range X.mulVecLin = U := by
  let b := Module.finBasis K U
  let X := Matrix.of fun i j => (b j).val i
  refine ⟨X,?_⟩
  rw [range_mulVecLin]
  change Submodule.span K (Set.range (U.subtype ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,U.range_subtype]

lemma gamma_matrix [Nonempty B] (F : Tensor K A B L) :
    ∃ (r : ℕ) (X : Matrix B (Fin r) K), 0 < X.rank ∧
      gamma F = ((probe F X).rank:ℝ) / X.rank := by
  obtain ⟨U,hu,e⟩ := gamma_mem F
  obtain ⟨X,hx⟩ := matrix_for U
  refine ⟨_,X,?_⟩
  rw [← finrank_range_mulVecLin,← finrank_span_range_col (probe F X),probe_span,hx]
  exact ⟨hu,e⟩

end BilinearRates
