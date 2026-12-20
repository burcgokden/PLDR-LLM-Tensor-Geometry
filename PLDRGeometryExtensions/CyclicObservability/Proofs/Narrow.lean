module

public import Proofs.Wire

/-! Explicit measurements with one missing feature column. The extra scalar
coordinate imposes the total-sum constraint on the symmetric array. -/
@[expose] public section
noncomputable section
namespace PLDR.Narrow
open Matrix Wires Panel Filter Topology
open scoped Matrix.Norms.Elementwise

abbrev Feature (q : ℕ) := Option (ZMod q)
abbrev Reads (q : ℕ) := Option (ZMod q × Option (Fin (q/2+1)))

variable {q : ℕ} [NeZero q]

def window (a : ZMod q) (j : Fin (q/2+1)) := a + (j.val : ZMod q)

def fill (z : Sym2 (Feature q) → ℝ) : Mat (Feature q) := Matrix.of fun i j => z s(i,j)

def measure (x : ZMod q → ℝ) (z : Sym2 (Feature q) → ℝ) : Reads q → ℝ
  | none => ∑ i, ∑ j, fill z i j
  | some (a,none) => (fill z * (1-average (Feature q))) none (some a)
  | some (a,some p) =>
    ∑ j : Fin (q/2+1), (fill z * (1-average (Feature q))) (some (window a j)) (some a) *
      x (window a j) ^ p.val

def array (x : ZMod q → ℝ) : Matrix (Reads q) (Sym2 (Feature q)) ℝ :=
  Matrix.of fun i j => measure x (Pi.single j 1) i

theorem apply_array (x : ZMod q → ℝ) (z : Sym2 (Feature q) → ℝ) :
    array x *ᵥ z = measure x z := by
  let L : (Sym2 (Feature q) → ℝ) →ₗ[ℝ] (Reads q → ℝ) :=
    { toFun := measure x
      map_add' := by
        intro u v
        have e : fill (u+v) = fill u + fill v := rfl
        funext i
        rcases i with _|⟨a,_|p⟩ <;>
          simp [measure,e,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro t u
        have e : fill (t • u) = t • fill u := rfl
        funext i
        rcases i with _|⟨a,_|p⟩ <;>
          simp [measure,e,Finset.mul_sum,mul_assoc,mul_add] }
  change (LinearMap.toMatrix' L) *ᵥ z = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem injective (hq : 2 ≤ q) (x : ZMod q → ℝ) (hx : Function.Injective x) :
    Function.Injective (array x).mulVec := by
  rw [← coe_mulVecLin,← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  rw [mulVecLin_apply,apply_array] at hz
  let R := fill z * (1-average (Feature q))
  have selected (i a : ZMod q) (hi : (i-a).val ≤ q/2) : R (some i) (some a) = 0 := by
    have hp : Function.Injective (window a) := by
      intro j k h
      have e := congrArg ZMod.val (add_left_cancel (show a + _ = a + _ from h))
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at e
      exact Fin.ext e
    have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (v := fun j => R (some (window a j)) (some a)) (hx.comp hp)
      (fun p => congrFun hz (some (a,some p)))
    let j : Fin (q/2+1) := ⟨(i-a).val,by omega⟩
    have e : window a j = i := by
      change a + ((i-a).val : ZMod q) = i
      rw [ZMod.natCast_zmod_val,add_sub_cancel]
    simpa only [e,Pi.zero_apply] using congrFun hv j
  have h : fill z = 0 := by
    refine anchor_kernel none _ ?_ (congrFun hz none) ?_ ?_
    · ext i j; simp [fill,Sym2.eq_swap]
    · rintro (_|a) ha
      · contradiction
      · exact congrFun hz (some (a,none))
    · rintro (_|i) (_|a) hi ha <;> try contradiction
      by_cases e : (i-a).val ≤ q/2
      · exact Or.inl (selected i a e)
      have hn : NeZero (i-a) := ⟨fun h => by simp [h] at e⟩
      have rev : (a-i).val = q-(i-a).val := by rw [← neg_sub,ZMod.val_neg_of_ne_zero]
      exact Or.inr (selected a i (by omega))
  funext p
  induction p using Sym2.inductionOn with
  | _ i j => exact congrArg (fun M => M i j) h

theorem generic {Θ J : Type} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (hq : 2 ≤ q) (x : ZMod q → ℝ) (hx : Function.Injective x)
    (A : Θ → Matrix J (Sym2 (Feature q)) ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun y => A y i j) θ)
    (u : ℕ → Θ) (L : ℕ → Matrix (Reads q) J ℝ)
    (ht : Tendsto (fun n => L n * A (u n)) atTop (𝓝 (array x))) :
    IsOpen {y | Function.Injective (A y).mulVec} ∧ Dense {y | Function.Injective (A y).mulVec} :=
  generic_of_limit A ha u L _ (injective hq x hx) ht

end PLDR.Narrow
