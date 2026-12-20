module

public import Proofs.ReuseSmooth

/-! Generic rank of repeated-symbol panels in shared parameter coordinates. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Reuse
open Matrix Wires Readout Visible Filter Topology Narrow
open scoped Matrix.Norms.Elementwise

variable {I A C : Type} {M : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype A] [DecidableEq A] [Fintype C] (r : Layout I A C) (p : Floors)

def full (m : ℕ) (B : I → I → Bool) :=
  {P | Function.Injective (jac (native r p m B) P)}

theorem transfer (hr : r.valid) (hp : p.valid) (hm : 1 + Fintype.card A ≤ M)
    (ι : A → I) (v : C → I → ℝ) (B : I → I → Bool)
    (h : ∀ s : Setup I A C, valid s → s.coord = ι →
      Dense {h | Function.Injective (jac (output s v B) h)}) :
    IsOpen (full r p M B) ∧ Dense (full r p M B) := by
  obtain ⟨s,hs,hc,H⟩ := realize r p hr hp hm ι v B
  obtain ⟨t,ht⟩ := (h s hs hc).nonempty
  obtain ⟨P,_,_,hP⟩ := H t
  have e : jac (native r p M B) P = jac (output s v B) t := by
    ext L u
    have a := line_derivative _ (native_analytic r p hr hp B) P L u
    simp only [hP] at a
    exact a.unique (line_derivative _ (analytic_output s v B hs) t L u)
  apply generic_jac _ (native_analytic r p hr hp B) P
  rw [e]
  exact ht

variable {d q : ℕ} [NeZero d] [NeZero q]

theorem repeated_cyclic (hd : 3 ≤ d) (hm : 1 + d ≤ M)
    (layout : Layout (ZMod d) (ZMod d) (Probe d)) (hr : layout.valid) (hp : p.valid) :
    IsOpen (full layout p M pickMask) ∧ Dense (full layout p M pickMask) := by
  let x (i : ZMod d) := (i.val : ℝ)
  have hx : Function.Injective x := by
    intro i j h
    apply ZMod.val_injective
    unfold x at h
    exact_mod_cast h
  exact transfer layout p hr hp (by simpa [ZMod.card] using hm) id (active x) pickMask
    (fun s hs hc => (cyclic_output hd x hx s hs hc).2)

theorem repeated_anchor (hq : 2 ≤ q) (hm : 1 + q ≤ M)
    (layout : Layout (Feature q) (ZMod q) (Option (Fin (q/2+1))))
    (hr : layout.valid) (hp : p.valid) :
    IsOpen (full layout p M narrowMask) ∧ Dense (full layout p M narrowMask) := by
  let x (i : ZMod q) := (i.val : ℝ)
  have hx : Function.Injective x := by
    intro i j h
    apply ZMod.val_injective
    unfold x at h
    exact_mod_cast h
  exact transfer layout p hr hp (by simpa [ZMod.card] using hm) some (narrowProbe x) narrowMask
    (fun s hs hc => (anchor_output hq x hx s hs hc).2)

end PLDR.Metric.Reuse
