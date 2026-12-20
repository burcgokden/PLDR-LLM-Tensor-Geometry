module

public import SliceCore.Capacity

/-! A rectangular system in one fewer ordinary feature gives the same
rectangle in the centered form. All entries off the deleted corner remain
available in the new column. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Finset

theorem one_label (d : ℕ) (c : Bool) : Rect (block d c) 1 1 := by
  refine ⟨fun _ _ x => if x = 1 then 1 else 0, fun T => ?_⟩
  let M (x y : Index d) := if x = 1 then T 0 y else if y = 1 then T 0 x else 0
  have hs (x y : Index d) : M x y = M y x := by
    by_cases h : x = 1 <;> by_cases k : y = 1 <;> simp [M,h,k]
  obtain ⟨z,hz⟩ := encode c M hs (by simp [M])
  refine ⟨fun _ => z, fun u y => ?_⟩
  have e : u = 0 := Subsingleton.elim _ _
  simp [action,ite_mul,hz,e]
  simp [M]

def enlarge {d : ℕ} (M : Index d → Index d → ℤ) (v : Index d → ℤ) :
    Index (d+1) → Index (d+1) → ℤ :=
  Fin.cases (Fin.cases 0 v) (fun x => Fin.cases (v x) (M x))

theorem extend_ordinary {d m q : ℕ} (h : Rect (block d false) m q) :
    Rect (block (d+1) true) m q := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun j u => Fin.cases 0 (A j u),fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (fun u y => T u y.succ)
  obtain ⟨z',hz'⟩ := hA (fun u _ => T u 0)
  let M (j : Fin m) (x y : Index d) := ∑ b, block d false b x y * z j b
  let v (j : Fin m) (x : Index d) := ∑ b, block d false b x 0 * z' j b
  have symm (j : Fin m) (x y : Index d) : M j x y = M j y x := by
    unfold M block
    rw [show s(x,y) = s(y,x) from Sym2.eq_swap]
  have symm' (j : Fin m) (x y : Index (d+1)) :
      enlarge (M j) (v j) x y = enlarge (M j) (v j) y x := by
    induction x using Fin.cases <;> induction y using Fin.cases <;> simp [enlarge]
    exact symm j _ _
  choose a ha using fun j => encode true (enlarge (M j) (v j)) (symm' j) (by simp [enlarge])
  refine ⟨a,fun u y => ?_⟩
  induction y using Fin.cases with
  | zero =>
    simpa [action,ha,Fin.sum_univ_succ,enlarge,v] using hz' u 0
  | succ y =>
    simpa [action,ha,Fin.sum_univ_succ,enlarge,M] using hz u y

end IntegralSlices
