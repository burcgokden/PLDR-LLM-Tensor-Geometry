module

public import Proofs.Rotary

/-! Construct the probe frame by orthonormalizing the left nullspace. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires

theorem frame (a d ν : ℕ) (h : d+ν ≤ a) (Q : Matrix (Fin a) (Fin d) ℝ) :
    ∃ U : Matrix (Fin a) (Fin ν) ℝ, Uᵀ * U = 1 ∧ Qᵀ * U = 0 ∧
      ∀ Z : Matrix (Fin ν) (Fin d) ℝ,
        (Q+U*Z)ᵀ * (Q+U*Z) = Qᵀ * Q + Zᵀ * Z := by
  let L := Qᵀ.toEuclideanLin
  have hn := L.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_euclideanSpace,Fintype.card_fin] at hn hl
  have hv : ν ≤ Module.finrank ℝ (LinearMap.ker L) := by omega
  let e := Fin.castLE hv
  let B := stdOrthonormalBasis ℝ (LinearMap.ker L)
  let U : Matrix (Fin a) (Fin ν) ℝ := Matrix.of fun i j => (B (e j)).val i
  have hU : Uᵀ * U = 1 := by
    ext i j
    have t := orthonormal_iff_ite.mp B.orthonormal (e j) (e i)
    change inner ℝ ((B (e j)).val) ((B (e i)).val) = _ at t
    rw [EuclideanSpace.inner_eq_star_dotProduct] at t
    have he : e j = e i ↔ i = j := by
      constructor
      · intro r; exact Fin.ext (congrArg (Fin.val (n := Module.finrank ℝ (LinearMap.ker L))) r.symm)
      · rintro rfl; rfl
    simpa [dotProduct,U,Matrix.mul_apply,he,Matrix.one_apply] using t
  have hQ : Qᵀ * U = 0 := by
    ext i j
    have hB := (B (e j)).property
    rw [LinearMap.mem_ker] at hB
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) hB
  exact ⟨U,hU,hQ,fun Z => Response.gram_panel Q U Z hU hQ⟩

end PLDR.Visible
