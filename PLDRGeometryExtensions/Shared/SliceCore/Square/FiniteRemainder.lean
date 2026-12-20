module
public import SliceCore.Square.Grouped

/-! The square sieve at every prime and in characteristic zero.
Only the isolated centered fourth power at width four lies outside
this proof of the integer ceiling. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Bounds
open RestrictedImage Research Research.Square

def FiniteStrata : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 12 ≤ n → ∀ c : Bool,
    1512 ≤ eta c (d+2:ℕ) ^ n * weight c (d+2:ℕ) ^ 4 →
      ∀ p : ℕ, p.Prime → ∀ [Fact p.Prime], Strata (ZMod p) d n c

theorem estimates_iff : Estimates ↔ FiniteStrata := by
  refine ⟨fun h d n hd hn c t => (h d n hd hn c t).1,?_⟩
  intro h d n hd hn c t
  exact ⟨h d n hd hn c t,fun _ _ _ _ => positive_incidence hd hn t⟩

theorem tail_of_finite (h : FiniteStrata) : Tail :=
  tail_of_square (square_of_estimates (estimates_iff.mpr h))

theorem integer_of_finite (four : Realizes 2 true 4 10) (h : FiniteStrata) : FullC1 :=
  full_iff_four_and_tail.mpr ⟨four,tail_of_finite h⟩


theorem finite_strata : FiniteStrata := by
  intro d n hd hn c test p _ _
  exact strata_of_sampling hd hn (Change.survey_field c hd test)

theorem estimates : Estimates := estimates_iff.mpr finite_strata
theorem square_all : SquareCriterion := square_of_estimates estimates
theorem tail_all : Tail := tail_of_finite finite_strata

theorem full_iff_four : FullC1 ↔ Realizes 2 true 4 10 :=
  ⟨fun h => (full_iff_four_and_tail.mp h).1,fun four => integer_of_finite four finite_strata⟩

theorem all_but_four {d N : ℕ} {c : Bool} (hd : 1 ≤ d)
    (h : ¬(d = 2 ∧ c = true ∧ N = 4)) : Realizes d c N (ceiling d c N) := by
  by_cases w : Incidence.window d N
  · exact Incidence.in_window hd w h
  by_cases a : exactRange d c N
  · exact covered_exact hd a
  by_cases b : Incidence.blockRange d c N
  · exact Incidence.of_blocks hd b
  have u : d+2 < N*2^N := by
    by_contra! k
    exact a (.inr (.inl (wide d N c k)))
  unfold Incidence.window at w
  exact tail_all d N hd (by omega) (by omega) u c a b

theorem threshold_except_four {d N : ℕ} {c : Bool} (hd : 1 ≤ d)
    (h : ¬(d = 2 ∧ c = true ∧ N = 4)) (m : ℕ)
    (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) := by
  apply Realizes.threshold
  exact all_but_four hd h

end IntegralSlices.Bounds
