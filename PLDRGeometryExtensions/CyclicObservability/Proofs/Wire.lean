module

public import Proofs.Reversal

/-! The common input and output label and the tensor powers of both
coefficient arrays. The second input has just one matrix. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires

abbrev OutputPower (F : Type) [AddCommGroup F] [Module ℝ F] (N : ℕ) :=
  PiTensorProduct ℝ (fun _ : Fin N => F)

abbrev Word (B I : Type) (N : ℕ) := Fin N → B × I

def coefficients {B I F : Type} [DecidableEq B] [DecidableEq I] [AddCommGroup F] [Module ℝ F]
    (U : Matrix B I ℝ → Matrix B I ℝ → F) (N : ℕ) (x y : Word B I N) : OutputPower F N :=
  PiTensorProduct.tprod ℝ (fun i => U (Matrix.single (x i).1 (x i).2 1)
    (Matrix.single (y i).1 (y i).2 1))

def wire {B I F : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    [AddCommGroup F] [Module ℝ F] (U : Matrix B I ℝ → Matrix B I ℝ → F) (N m : ℕ) : Prop :=
  let W := Word B I N
  ∃ (A : Fin m → Mat W) (D : Mat W)
    (L : Fin m → OutputPower F N →ₗ[ℝ] OutputPower (Mat I) N),
    ∀ u v : W, (∑ j, ∑ x, ∑ y, (A j u x * D v y) • L j (coefficients U N x y)) =
      coefficients (fun X Y : Matrix B I ℝ => Xᵀ * Y) N u v

variable {B I F G : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem transport {U : Matrix B I ℝ → Matrix B I ℝ → F}
    {V : Matrix B I ℝ → Matrix B I ℝ → G} (R : F →ₗ[ℝ] G)
    (h : ∀ X Y, R (U X Y) = V X Y) {N m : ℕ} (hv : wire V N m) : wire U N m := by
  obtain ⟨A,D,L,hL⟩ := hv
  let T : OutputPower F N →ₗ[ℝ] OutputPower G N :=
    PiTensorProduct.map (fun _ : Fin N => R)
  have e (x y : Word B I N) : T (coefficients U N x y) = coefficients V N x y := by
    simp only [T,coefficients,PiTensorProduct.map_tprod,h]
  refine ⟨A,D,fun j => (L j).comp T,fun u v => ?_⟩
  simpa only [LinearMap.comp_apply,e] using hL u v

theorem cost [Nonempty I] (J : Mat I →ₗ[ℝ] F)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1) (N m : ℕ) :
    wire (response (B := B) J) N m ↔ wire (centered (B := B) (I := I)) N m := by
  obtain ⟨A,hA⟩ := forward (B := B) J
  obtain ⟨D,hD⟩ := backward (B := B) J ((rank_iff J).mp h)
  exact ⟨transport A hA,transport D hD⟩

omit [DecidableEq B] in
theorem prices [Nonempty I] (J : Mat I →ₗ[ℝ] F)
    (h : Module.finrank ℝ (LinearMap.range (J.comp (space I).subtype)) =
      (Fintype.card I + 1).choose 2 - 1)
    (p : (Matrix B I ℝ → Matrix B I ℝ → Mat I) → ℝ)
    (q : (Matrix B I ℝ → Matrix B I ℝ → F) → ℝ)
    (hp : ∀ X Y, restricts X Y → q Y ≤ p X)
    (hq : ∀ X Y, restricts Y X → p X ≤ q Y) :
    p centered = q (response J) := by
  obtain ⟨A,hA⟩ := forward (B := B) J
  obtain ⟨D,hD⟩ := backward (B := B) J ((rank_iff J).mp h)
  exact le_antisymm (hq _ _ ⟨LinearMap.id,LinearMap.id,D,hD⟩)
    (hp _ _ ⟨LinearMap.id,LinearMap.id,A,hA⟩)

end PLDR.Visible
