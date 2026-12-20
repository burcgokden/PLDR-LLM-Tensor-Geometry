module

public import SliceCore.KernelThree
public import SliceCore.LocalGlobal

/-! Two centered width-three cases by kernel propagation, without a large
determinant computation. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Three

theorem plain (q : ℕ) (h : 2 ≤ q) : Rect V q (grow 1 true q) := grows 1 true le_rfl q h

theorem three : Realizes 1 true 3 6 := by
  have a : Rect V 6 10 := plain 6 (by decide)
  have b : Active (words V 1) V (Fin 10) (Fin 16) := carry_start (active_group 2)
  have c : Rect (words V 2) 10 27 := carry_close b (plain 16 (by decide))
  exact (a.step c).realize (by decide)

theorem five : Realizes 1 true 5 19 := by
  have a : Active (words V 1) V (Fin 19) (Fin 31) := carry_start (active_group 5)
  have b : Active (words V 2) V (Fin 19) (Fin 52) := carry_step a (active_group 9)
  have c : Active (words V 3) V (Fin 19) (Fin 87) := carry_step b (active_group 16)
  have d : Rect (words V 4) 19 146 := carry_close c (plain 87 (by decide))
  have e : Rect (words V 5) 19 243 :=
    (d.compose (plain 146 (by decide))).relabel _ _ (flip_word V 4)
  exact e.realize (by decide)

end IntegralSlices.Three
