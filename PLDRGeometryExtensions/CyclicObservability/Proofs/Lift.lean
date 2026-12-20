module

public import Proofs.Smooth

/-! Larger vocabularies and larger analytic parameter spaces. Only the
realizability of forward values up to a vocabulary shift is required.
No differential identity or rank condition is assumed. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric.Readout
open Matrix Wires Filter Topology Panel Visible Finset
open scoped Matrix.Norms.Elementwise

variable {d M : ℕ} [NeZero d] {Θ O : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [Fintype O]

theorem remove_fixed {B : Type} [Fintype B] [Nonempty B] (v : B → ℝ) (c : ℝ) :
    removeMean (fun i => removeMean v i + c) = removeMean v := by
  funext i
  have h : (Fintype.card B : ℝ) ≠ 0 := by positivity
  simp [removeMean,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  field_simp
  ring

theorem generic_extension (hd : 3 ≤ d) (hm : 2*d ≤ M)
    (bs es : List ℝ) (hbs : ∀ e ∈ bs, 0 < e) (hne : es ≠ []) (hes : ∀ e ∈ es, 0 < e)
    (t : Bool) (δ e f ρ : ℝ) (he : 0 < e) (hf : 0 < f) (ν : ℕ)
    (R : Symbol d → Mat (ZMod d)) (hr : ∀ k, R k * (R k)ᵀ = 1)
    (A : Probe d × O → Θ × Mat (ZMod d) → ℝ)
    (ha : ∀ j θ, AnalyticAt ℝ (A j) (θ,0))
    (ι : (Option (ZMod d) ⊕ Probe d) ↪ O)
    (hs : ∀ E : Matrix (Fin M) (Symbol d) ℝ, Eᵀ * E = 1 → (∀ k, ∑ i, E i k = 0) →
      ∀ Q K V : Matrix (ZMod d) (Fin M) ℝ, ∃ θ : Θ,
      ∀ j L (s : ℝ), ∃ c : ℝ, ∀ i, A (j,ι i) (θ,s • L) =
        decoder E bs es t δ e f ρ ν R Q K V j L s i + c) :
    IsOpen {θ | Function.Injective (jac A θ)} ∧ Dense {θ | Function.Injective (jac A θ)} := by
  obtain ⟨E,ho,hc,Q,K,V,h⟩ := native_witness hd hm bs es hbs hne hes t δ e f ρ he hf ν R hr
  obtain ⟨θ,hθ⟩ := hs E ho hc Q K V
  apply generic_jac A ha θ
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro L hz
  apply Subtype.ext
  apply (h L.val L.property).2
  intro j i
  let g := fun (s : ℝ) i => A (j,ι i) (θ,s • L.val)
  have eq : (fun s => decoder E bs es t δ e f ρ ν R Q K V j L.val s i) =
      fun s => removeMean (g s) i := by
    funext s
    obtain ⟨c,hc'⟩ := hθ j L.val s
    rw [show g s = _ from funext hc']
    exact (congrFun (remove_fixed _ c) i).symm
  have hg (i) : HasDerivAt (fun s => g s i) 0 0 := by
    have a := line_derivative A ha θ L (j,ι i)
    rw [hz] at a
    exact a
  rw [eq]
  have b := (hg i).sub ((HasDerivAt.fun_sum (u:=univ) (fun k _ => hg k)).div_const
    (Fintype.card (Option (ZMod d) ⊕ Probe d) : ℝ))
  simpa [removeMean,Pi.sub_def] using! b.deriv

end PLDR.Metric.Readout
