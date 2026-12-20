module

public import SliceCore.NineteenData
public import SliceCore.Several

@[expose] public section
noncomputable section
namespace IntegralSlices.Nineteen
open Finset

theorem four (f : H → I → ℤ) : ∃ z, ∀ u y, action V B z u y = f u y := by
  apply block_solve
  intro G _ Z hd ho
  have hit {t : T} {x : I} {u : H} (e : pick t x = some u) (y : I) :
      test B Z x y t = Z u y := by simp [test,B,e,ite_smul]
  have vanish (n : ℕ) : ∀ u y, level u y < n → Z u y = 0 := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro u y hy
      let x := pos u y
      let t := tag u y
      have hc : check u y = true := verified u.1 u.2 y
      change (decide (pick t x = some u) &&
        if x=y then decide (y ≠ 0) else earlier x (level u y) (pick t y)) = true at hc
      rw [Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨h,e⟩ := hc
      by_cases hxy : x=y
      · rw [ite_eq_left hxy,decide_eq_true_eq] at e
        exact (hit h y).symm.trans (by rw [hxy,hd _ (fun _ => e)]; rfl)
      rw [ite_eq_right hxy] at e
      have g : test B Z y x t = 0 := by
        cases h' : pick t y with
        | none => simp [test,B,h']
        | some v =>
          rw [h',earlier,decide_eq_true_eq] at e
          rw [hit h',ih v x (by omega)]
      have a := congrFun (ho x y hxy) t
      rw [Pi.add_apply,hit h,g,add_zero] at a
      exact a
  exact fun u y => vanish _ u y (Nat.lt_succ_self _)

end IntegralSlices.Nineteen
