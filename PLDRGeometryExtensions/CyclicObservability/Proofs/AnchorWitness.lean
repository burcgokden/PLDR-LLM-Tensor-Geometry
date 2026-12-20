module

public import Proofs.Witness

/-! At width q+1 use q active columns and an anchor row. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric
open Matrix Wires Filter Topology Narrow
open scoped Matrix.Norms.Elementwise
variable {q : ℕ} [NeZero q]

def narrowProbe (x : ZMod q → ℝ) : Option (Fin (q/2+1)) → Feature q → ℝ
  | none, none => 1
  | some p, some i => x i ^ p.val
  | _, _ => 0

def narrowMask : Feature q → Feature q → Bool
  | _, none => false
  | none, some _ => true
  | some i, some a => decide (i ∈ Finset.univ.image (window a))

def anchorPanel (es : List ℝ) (t : Bool) (δ : ℝ) (x : ZMod q → ℝ)
    (D : ℕ → Option (Fin (q/2+1)) → Mat (Feature q)) :=
  panel es t δ (fun w : Sym2 (Feature q) => fill (Pi.single w 1))
    (fun w => array x none w) (fun j : ZMod q × Option (Fin (q/2+1)) => some j.1)
    (fun j => narrowProbe x j.2) narrowMask (fun n j => D n j.2)

theorem anchor_witness (hq : 2 ≤ q) (es : List ℝ) (hne : es ≠ [])
    (he : ∀ e ∈ es, 0 < e) (t : Bool) (δ : ℝ) (x : ZMod q → ℝ)
    (hx : Function.Injective x) (D : ℕ → Option (Fin (q/2+1)) → Mat (Feature q))
    (hD : ∀ j i, Tendsto (fun n => D n j i) atTop (𝓝 0)) :
    Tendsto (anchorPanel es t δ x D) atTop (𝓝 (array x)) ∧
    ∀ᶠ n in atTop, Function.Injective (anchorPanel es t δ x D n).mulVec := by
  unfold anchorPanel
  refine witness es hne he t δ (fun w : Sym2 (Feature q) => fill (Pi.single w 1))
    (fun w => array x none w) (fun j : ZMod q × Option (Fin (q/2+1)) => some j.1)
    (fun j => narrowProbe x j.2) narrowMask (fun n j => D n j.2)
    (fun j => hD j.2) (array x) (Narrow.injective hq x hx) (fun _ => rfl) ?_
  rintro ⟨a,_|p⟩ w
  · simp [narrowMask,narrowProbe,array,Narrow.measure,Fintype.sum_option]
  have hi : Function.Injective (window a) := by
    intro j k h
    have e := congrArg ZMod.val (add_left_cancel (show a + _ = a + _ from h))
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at e
    exact Fin.ext e
  simp only [Fintype.sum_option,narrowMask,narrowProbe,decide_eq_true_eq,array,of_apply,
    Narrow.measure,ite_true,zero_mul,zero_add]
  rw [window_sum _ hi]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end PLDR.Metric
