module

public import RealCore.SliceProjectors

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! Restoring the common token factor of the Gram coefficient arrays.
It connects the inputs, independently of the selector on input one and
the output. All matrices use input pairs as rows and outputs as columns. -/

noncomputable section
namespace PLDR.Wires
open Matrix Slices
open scoped Kronecker

variable {S I J K M O V : Type}

/-- Multiply each feature block by the corresponding input coefficient.
For T = 1 the off-token blocks vanish and every diagonal block is X. -/
def tokenBlocks (T : Mat S) (X : Matrix (I × J) O ℝ) :
    Matrix ((S × I) × (S × J)) O ℝ :=
  Matrix.of fun p o => T p.1.1 p.2.1 * X (p.1.2, p.2.2) o

variable [Fintype S] [DecidableEq S] [Fintype I] [Fintype J] [Fintype O]

/-- Acting separately at the two input sites and then combining output
coordinates leaves the common input factor unchanged. -/
theorem token_action (T : Mat S) (X : Matrix (I × J) O ℝ)
    (A : Matrix K I ℝ) (B : Matrix M J ℝ) (R : Matrix O V ℝ) :
    (((1 : Mat S) ⊗ₖ A) ⊗ₖ ((1 : Mat S) ⊗ₖ B)) * tokenBlocks T X * R =
      tokenBlocks T ((A ⊗ₖ B) * X * R) := by
  have inputs : (((1 : Mat S) ⊗ₖ A) ⊗ₖ ((1 : Mat S) ⊗ₖ B)) * tokenBlocks T X =
      tokenBlocks T ((A ⊗ₖ B) * X) := by
    ext ⟨⟨s,k⟩,⟨t,m⟩⟩ o
    simp [Matrix.mul_apply, tokenBlocks, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, mul_ite, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [inputs]
  generalize (A ⊗ₖ B) * X = Y
  ext p v
  simp only [Matrix.mul_apply, tokenBlocks, of_apply, Finset.mul_sum, mul_assoc]

/-- Pick the selectors and output map before choosing the token index type.
For N copies that type can be the words of length N on the token alphabet. -/
def TokenRecovery [DecidableEq I] (X : PairMatrix I) (p : ℝ) (B : Mat I) : Prop :=
  ∃ g : List (Signed I), g.length = ⌈(1 + Real.log (Fintype.card (I × I))) / p⌉₊ ∧
    ∃ L : Matrix (I × I) (Fin g.length × (I × I)) ℝ,
      ∀ (W : Type) [Fintype W] [DecidableEq W],
        (((1 : Mat W) ⊗ₖ selectFirst (firstAction ∘ g.get)) ⊗ₖ ((1 : Mat W) ⊗ₖ B)) *
          tokenBlocks (1 : Mat W) (attachWire (Fin g.length) X) * Lᵀ =
          tokenBlocks (1 : Mat W) (blockSlices (full I))

theorem FeatureRecovery.with_tokens [DecidableEq I] {X : PairMatrix I}
    {p : ℝ} {B : Mat I} (h : FeatureRecovery X p B) : TokenRecovery X p B := by
  obtain ⟨g, size, L, recover⟩ := h
  refine ⟨g, size, L, ?_⟩
  intro W _ _
  rw [token_action, recover]

/-- Both polarizations admit the same second action at every selector value.
The feature action at every power comes from a single matrix B. -/
theorem polar_token_recovery [Fintype K] [DecidableEq K]
    (h : 3 ≤ Fintype.card (Option K)) (centered : Bool) :
    let d : ℝ := Fintype.card (Option K)
    let rank : ℝ := d*(d+1)/2 - (if centered then 1 else 0)
    let P : Mat (Option K) := if centered then centering (Option K) else 1
    ∃ B, ∀ N : ℕ, TokenRecovery (power (blockSlices (polar P)) N)
      ((rank/d^2)^N) (secondPower B N) := by
  obtain ⟨B, hB⟩ := polar_recovery h centered
  exact ⟨B, fun N => (hB N).with_tokens⟩

abbrev Feature64 := Option (Fin 63)

/-- The centered covering construction at head width 64. -/
theorem centered_token64 : ∃ B : Mat Feature64, ∀ N : ℕ,
    TokenRecovery (power (blockSlices (polar (centering Feature64))) N)
      (((2079:ℝ)/4096)^N) (secondPower B N) := by
  have h : 3 ≤ Fintype.card Feature64 := by simp [Feature64]
  have h' := polar_token_recovery (K := Fin 63) h true
  norm_num [Feature64] at h' ⊢
  exact h'

/-- The uncentered covering construction at head width 64. -/
theorem full_token64 : ∃ B : Mat Feature64, ∀ N : ℕ,
    TokenRecovery (power (blockSlices (polar 1)) N)
      (((2080:ℝ)/4096)^N) (secondPower B N) := by
  have h : 3 ≤ Fintype.card Feature64 := by simp [Feature64]
  have h' := polar_token_recovery (K := Fin 63) h false
  norm_num [Feature64] at h' ⊢
  exact h'

/-- Read just one nonempty diagonal block of the target. The source can
mix features and tokens and O indexes its compressed output coordinates. -/
theorem cut_with_tokens {U I W O J : Type} [Fintype U] [Fintype I] [DecidableEq I]
    [Fintype W] [Nonempty W] [DecidableEq W] [Fintype O] [Fintype J]
    (X : Matrix U (J × O) ℝ) (F : Matrix ((W × I) × (W × I)) U ℝ)
    (L : Matrix (I × I) (J × O) ℝ)
    (h : F * X * Lᵀ = tokenBlocks (1 : Mat W) (blockSlices (full I))) :
    Fintype.card I ^ 2 ≤ Fintype.card J * Fintype.card O := by
  obtain ⟨w⟩ := ‹Nonempty W›
  let emb : (I × I) → ((W × I) × (W × I)) := fun p => ((w, p.1), (w, p.2))
  apply cut_bound X (F.submatrix emb id) L
  ext p q
  have hv := congrArg (fun M => M (emb p) q) h
  simpa [Matrix.mul_apply, emb, tokenBlocks] using hv

/-- Output cut for an uncompressed slice matrix. Factor X through its range
and apply the second factor within every selector block. The input map may
mix tokens and features. The token type must be nonempty. -/
theorem raw_cut_with_tokens [DecidableEq I] [DecidableEq J] [Nonempty S]
    (X : Matrix (I × I) O ℝ)
    (F : Matrix ((S × I) × (S × I)) ((S × J × I) × (S × I)) ℝ)
    (L : Matrix (I × I) (J × O) ℝ)
    (h : F * tokenBlocks (1 : Mat S) (attachWire J X) * Lᵀ =
       tokenBlocks (1 : Mat S) (blockSlices (full I))) :
    Fintype.card I ^ 2 ≤ Fintype.card J * X.rank := by
  classical
  let f := X.mulVecLin
  let e : LinearMap.range f ≃ₗ[ℝ] (Fin X.rank → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Matrix.finrank_range_mulVecLin, f])
  let a := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let b := e.toLinearMap.comp f.rangeRestrict
  let A := LinearMap.toMatrix' a
  let B := LinearMap.toMatrix' b
  have hab : a.comp b = f := by ext v; simp [a,b]
  have hf : A * B = X := by
    unfold A B
    rw [← LinearMap.toMatrix'_comp, hab, show f = X.mulVecLin from rfl,
        Matrix.toMatrix'_mulVecLin]
  let D : Matrix (J × Fin X.rank) (J × O) ℝ :=
    Matrix.of fun i j => if i.1 = j.1 then B i.2 j.2 else 0
  let Y := tokenBlocks (1 : Mat S) (attachWire J A)
  have eq : Y * D = tokenBlocks (1 : Mat S) (attachWire J X) := by
    ext ⟨⟨s,j,i⟩,⟨t,k⟩⟩ ⟨l,o⟩
    have he := congrArg (fun M => M (i,k) o) hf
    simp only [Matrix.mul_apply] at he
    by_cases hst : s = t <;> by_cases hjl : j = l <;>
      simp [Y, D, tokenBlocks, attachWire, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_prod_type, hst, hjl, ite_mul, mul_ite, he]
  have hr : F * Y * (L * Dᵀ)ᵀ = tokenBlocks (1 : Mat S) (blockSlices (full I)) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc F Y, eq, h]
  simpa using cut_with_tokens Y F (L * Dᵀ) hr

end PLDR.Wires
