module

public import Proofs.Differential

/-! A reverse restriction, allowing arbitrary local linear maps at all three
sites, exists exactly at full output rank. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires

def centered {B I : Type} [Fintype B] [Fintype I] [DecidableEq I]
    (X Y : Matrix B I ℝ) : Mat I := symPart (Xᵀ * Y) * (1-average I)

def response {B I F : Type} [Fintype B] [Fintype I] [AddCommGroup F] [Module ℝ F]
    (J : Mat I →ₗ[ℝ] F) (X Y : Matrix B I ℝ) : F := J (project (Xᵀ * Y))

def restricts {B I F G : Type} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (U : Matrix B I ℝ → Matrix B I ℝ → F) (V : Matrix B I ℝ → Matrix B I ℝ → G) : Prop :=
  ∃ (A D : Matrix B I ℝ →ₗ[ℝ] Matrix B I ℝ) (L : F →ₗ[ℝ] G),
    ∀ X Y, L (U (A X) (D Y)) = V X Y

variable {B I F : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B]
    [AddCommGroup F] [Module ℝ F]

omit [Nonempty I] in
theorem forward (J : Mat I →ₗ[ℝ] F) :
    ∃ A : Mat I →ₗ[ℝ] F, ∀ X Y : Matrix B I ℝ, A (centered X Y) = response J X Y := by
  refine ⟨J.comp (recover (average I)),fun X Y => ?_⟩
  rw [LinearMap.comp_apply,centered,recover_project,response]

omit [DecidableEq I] in
theorem rank_iff (J : Mat I →ₗ[ℝ] F) :
    Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1 ↔
    Function.Injective (J.comp (space I).subtype) := by
  rw [← dimension]
  refine ⟨fun h => ?_,LinearMap.finrank_range_of_inj⟩
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have e := (J.comp (space I).subtype).finrank_range_add_finrank_ker
  omega

theorem backward (J : Mat I →ₗ[ℝ] F) (h : Function.Injective (J.comp (space I).subtype)) :
    ∃ A : F →ₗ[ℝ] Mat I, ∀ X Y : Matrix B I ℝ, A (response J X Y) = centered X Y := by
  obtain ⟨K,hK⟩ := (J.comp (space I).subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let R : Mat I →ₗ[ℝ] Mat I :=
    { toFun M := M * (1-average I)
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
  refine ⟨R.comp ((space I).subtype.comp K),fun X Y => ?_⟩
  let Z : space I := ⟨project (Xᵀ * Y), subtract _ (symmetric _)⟩
  have e : K (J Z.val) = Z := LinearMap.congr_fun hK Z
  change (K (J Z.val)).val * (1-average I) = _
  rw [e]
  exact project_mul _

theorem only_if [Nonempty B] (J : Mat I →ₗ[ℝ] F)
    (h : restricts (response (B := B) J) centered) :
    Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1 := by
  classical
  obtain ⟨A,D,L,h⟩ := h
  let T := J.comp (space I).subtype
  let R := (recover (average I)).comp L
  let P := (LinearMap.range T).map R
  have mem (X Y : Matrix B I ℝ) : project (Xᵀ * Y) ∈ P := by
    refine ⟨response J (A X) (D Y),?_,?_⟩
    · exact ⟨⟨project ((A X)ᵀ * D Y),subtract _ (symmetric _)⟩,rfl⟩
    · dsimp only [R,LinearMap.comp_apply]
      rw [h,centered,recover_project]
  have all (M : Mat I) : project M ∈ P := by
    induction M using Matrix.induction_on' with
    | h_zero => simp [project,symPart]
    | h_add M N u v =>
      have a : symPart (M+N) = symPart M + symPart N := by
        simp only [symPart,transpose_add,smul_add]; abel
      rw [project,a,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
      exact P.add_mem u v
    | h_std_basis i j x =>
      let b := Classical.arbitrary B
      simpa only [transpose_single,single_mul_single_same,one_mul] using
        mem (single b i 1) (single b j x)
  have inc : space I ≤ P := by
    intro M hM
    have a := all M
    rw [project,fixed M hM.1,hM.2,sub_zero] at a
    exact a
  rw [← dimension]
  exact le_antisymm T.finrank_range_le
    ((Submodule.finrank_mono inc).trans (Submodule.finrank_map_le R _))

theorem criterion [Nonempty B] (J : Mat I →ₗ[ℝ] F) :
    (restricts (centered (B := B) (I := I)) (response J) ∧
      restricts (response (B := B) J) centered) ↔
    Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1 := by
  refine ⟨fun h => only_if J h.2,fun h => ?_⟩
  obtain ⟨A,hA⟩ := forward (B := B) J
  obtain ⟨D,hD⟩ := backward (B := B) J ((rank_iff J).mp h)
  exact ⟨⟨LinearMap.id,LinearMap.id,A,hA⟩,⟨LinearMap.id,LinearMap.id,D,hD⟩⟩

end PLDR.Visible
