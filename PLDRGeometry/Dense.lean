module

public import PLDRGeometry.Model

@[expose] public section

/-! The grouped token index is an encoding of two separate token wires.
Projection here acts on the two feature factors only. -/
noncomputable section
open Finset
namespace PLDR.Coding

variable {I L U V : Type} {n : ℕ}

def pairWords (U V : Type) (n : ℕ) :
    Word U n × Word V n ≃ Word (U × V) n where
  toFun p k := (p.1 k, p.2 k)
  invFun w := (fun k => (w k).1, fun k => (w k).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two token conditions are respectively a query-to-output and
a key-to-output equality. The feature condition joins the inputs. -/
theorem dense_split [DecidableEq I] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (i j : I)
    (q q' : Word U n) (k k' : Word V n) :
    dense I (Word (U × V) n) i
      (j, pairWords U V n (q,k), pairWords U V n (q',k')) =
    if i = j ∧ q = q' ∧ k = k' then
      (Real.sqrt (Fintype.card (Word (U × V) n)))⁻¹ else 0 := by
  simp only [dense, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

abbrev Columns (I L : Type) := I × L × L

variable [DecidableEq I]

def both (S : Finset I) (X : I → Columns I L → ℝ) (i : I) (j : Columns I L) :=
  if i ∈ S ∧ j.1 ∈ S then X i j else 0

theorem both_contracts [Fintype I] [Fintype L] (S : Finset I)
    (X : I → Columns I L → ℝ) : frobSq (both S X) ≤ frobSq X := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    unfold both
    split
    · exact le_rfl
    · simpa using (_root_.sq_nonneg (X i j))

variable [Fintype L] [DecidableEq L]

theorem both_mask (S : Finset I) :
    both S (dense I L) = mask S (dense I L) := by
  funext i j
  by_cases h : i = j.1
  · simp [both,mask,h]
  · simp [both,mask,dense,h]

theorem masked_wire (S : Finset I) (i j : S) (x y : L) :
    mask S (dense I L) i.val (j.val,x,y) = dense (↥S) L i (j,x,y) := by
  simp [mask,dense,i.property]

theorem both_overlap [Fintype I] (S : Finset I) (X : I → Columns I L → ℝ) :
    dotF (both S X) (mask S (dense I L)) = dotF X (mask S (dense I L)) := by
  rw [← both_mask]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold both
  split <;> simp

end PLDR.Coding
