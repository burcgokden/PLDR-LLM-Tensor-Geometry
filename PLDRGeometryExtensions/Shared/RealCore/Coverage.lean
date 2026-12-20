module

public import RealCore.Balance
public import RealCore.WireRate

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! From a balanced projector to a finite list of translates.
The application supplies the projections onto the uncovered spaces, their
integer traces and the nesting and annihilation identities. -/
noncomputable section
namespace PLDR.Wires
open Matrix

/-- P and Q describe the deficit before and after taking the span with
the range of J. The increment in covered dimension dominates the overlap. -/
theorem trace_gain {A : Type} [Fintype A] [DecidableEq A]
    (P Q J : Matrix A A ℝ)
    (sym : (P-Q)ᵀ = P-Q) (idem : (P-Q)*(P-Q) = P-Q)
    (symJ : Jᵀ = J) (idemJ : J*J = J) (ann : Q*J = 0) :
    (P*J).trace ≤ P.trace - Q.trace := by
  let F := (P-Q)*(1-J)
  have nonneg : 0 ≤ (F*Fᵀ).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, ← pow_two]
    positivity
  have hc : ((1 : Matrix A A ℝ)-J)*(1-J) = 1-J := by
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, idemJ, sub_self, sub_zero]
  unfold F at nonneg
  rw [transpose_mul, sym, transpose_sub, transpose_one, symJ, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (1-J) (1-J), hc, Matrix.trace_mul_cycle, idem,
      mul_sub, Matrix.mul_one, Matrix.trace_sub, sub_mul, ann, sub_zero, Matrix.trace_sub] at nonneg
  exact sub_nonneg.mp nonneg

/-- The length is explicit. At density p = (r/d²)^N and initial deficit
d^(2N) this is the upper bound in the wire corollary. -/
theorem coverage {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : PairMatrix I} {p : ℝ} (pos : 0 < p) (hp : p ≤ 1) (bal : Balanced T p)
    (sym : Tᵀ = T) (idem : T*T = T)
    (P : List (Signed I) → PairMatrix I) (h : List (Signed I) → ℕ)
    (start : 0 < h []) (ht : ∀ s, (P s).trace = (h s : ℝ))
    (nested : ∀ s g, let R := P s - P (g::s)
                     Rᵀ = R ∧ R*R = R)
    (ann : ∀ s g, P (g::s) * translateFirst T g = 0) :
    ∃ s, s.length = ⌈(1 + Real.log (h [])) / p⌉₊ ∧ h s = 0 := by
  refine greedy h (fun s g => (P s * translateFirst T g).trace) hp ?_ ?_ _
    (cover_stop (by exact_mod_cast start) pos hp)
  · intro s
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, signed_average bal, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, ht]
    exact le_of_eq (by ring)
  · intro s g
    have hj := translated_projector sym idem g
    rw [← ht s, ← ht (g::s)]
    exact trace_gain _ _ _ (nested s g).1 (nested s g).2 hj.1 hj.2 (ann s g)

end PLDR.Wires
