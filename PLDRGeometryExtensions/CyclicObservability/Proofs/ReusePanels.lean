module

public import Proofs.ReuseJac

/-! Cyclic and anchor panels with a repeated-symbol softmax. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Finset Visible Panel Narrow Filter
open scoped Matrix.Norms.Elementwise

variable {d q : ℕ} [NeZero q] [NeZero d]

theorem cyclic_output (hd : 3 ≤ d) (x : ZMod d → ℝ) (hx : Function.Injective x)
    (s : Setup (ZMod d) (ZMod d) (Probe d)) (hs : valid s) (hc : s.coord = id) :
    IsOpen {h | Function.Injective (jac (output s (active x) pickMask) h)} ∧
    Dense {h | Function.Injective (jac (output s (active x) pickMask) h)} := by
  apply generic s _ _ hs
  · exact fun i hi => False.elim (hi i (by rw [hc]; rfl))
  intro L hz
  have he := hs.2.2.2.2.1
  let D : ℕ → Probe d → Mat (ZMod d) := fun _ _ => 0
  have h := cyclic_witness hd s.es hs.2.2.2.1 he s.tied s.δ x hx D
    (fun _ _ => tendsto_const_nhds)
  obtain ⟨n,hn⟩ := h.2.exists
  apply cyclic_kernel_at x s.es s.tied s.δ 1 one_ne_zero D n hn L.val L.property
  intro j
  simpa [first,D] using hz j

private theorem total_zero {I : Type} [Fintype I] [Nonempty I] (L : space I) :
    ∑ i, ∑ j, L.val i j = 0 := by
  let k := Classical.arbitrary I
  have eq := congrArg (fun M : Mat I => M k k) L.property.2
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  refine (Finset.sum_comm (s:=univ) (t:=univ) (f:=fun i j => L.val i j)).trans ?_
  simp only [Matrix.mul_apply,average,of_apply,← Finset.mul_sum,← Finset.sum_mul,
    Matrix.zero_apply] at eq
  simpa [hc] using eq

theorem anchor_output (hq : 2 ≤ q) (x : ZMod q → ℝ) (hx : Function.Injective x)
    (s : Setup (Feature q) (ZMod q) (Option (Fin (q/2+1)))) (hs : valid s)
    (hc : s.coord = some) :
    IsOpen {h | Function.Injective (jac (output s (narrowProbe x) narrowMask) h)} ∧
    Dense {h | Function.Injective (jac (output s (narrowProbe x) narrowMask) h)} := by
  apply generic s _ _ hs
  · rintro (_|i) hi l
    · cases l <;> rfl
    · exact False.elim (hi i (by rw [hc]))
  intro L hz
  let D : ℕ → Option (Fin (q/2+1)) → Mat (Feature q) := fun _ _ => 0
  have h := anchor_witness hq s.es hs.2.2.2.1 hs.2.2.2.2.1 s.tied s.δ x hx D
    (fun _ _ => tendsto_const_nhds)
  obtain ⟨n,hn⟩ := h.2.exists
  let z : Sym2 (Feature q) → ℝ := Sym2.lift ⟨fun i j => L.val i j,
    fun i j => congrArg (fun M : Mat (Feature q) => M j i) L.property.1⟩
  let basis := fun w : Sym2 (Feature q) => fill (Pi.single w 1)
  have hL : direction basis z = L.val := by
    ext i j
    simp [direction,basis,Matrix.sum_apply,fill,Pi.single_apply,mul_ite,z]
  have e : anchorPanel s.es s.tied s.δ x D n *ᵥ z = 0 := by
    funext y
    rcases y with _|⟨a,p⟩
    · change (array x *ᵥ z) none = 0
      rw [apply_array]
      exact total_zero L
    · have ht : tangent s.es s.tied s.δ 1 (narrowProbe x p) narrowMask (D n p) L.val = 0 := by
        simpa [first,D] using hz p
      exact contraction s.es s.tied s.δ 1 one_ne_zero (narrowProbe x p) narrowMask (D n p)
        basis z (some a) (by rw [hL,ht]; rfl)
  have hz' := hn (e.trans (Matrix.mulVec_zero _).symm)
  rw [← hL,hz']
  simp [direction]

end PLDR.Metric.Reuse
