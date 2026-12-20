module

public import SliceCore.Dual

/-! Alternating arrays on a path. The proof takes place in an arbitrary
abelian group and never cancels a nonunit scalar. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
namespace Path
variable {k : ℕ} {H : Type} [AddCommGroup H]

theorem zero (f g : H →+ H)
    (hinj : Function.Injective (fun x => f (g x) - g (f x)))
    (X : Fin (k+1) → Fin (k+1) → H) (Y : Fin (k+1) → Fin k → H)
    (diag : ∀ i, X i i = 0) (skew : ∀ i j, X i j = -X j i)
    (mix : ∀ i a, Y i a = f (X i a.castSucc) + g (X i a.succ))
    (loop : ∀ a : Fin k, f (Y a.castSucc a) + g (Y a.succ a) = 0)
    (edge : ∀ a b : Fin k, a ≠ b →
      f (Y a.castSucc b) + g (Y a.succ b) +
        (f (Y b.castSucc a) + g (Y b.succ a)) = 0) :
    (∀ i j, X i j = 0) ∧ (∀ i a, Y i a = 0) := by
  have step1 (a : Fin k) : X a.castSucc a.succ = 0 := by
    apply hinj
    have l := loop a
    simp only [mix, diag, skew a.succ a.castSucc, map_zero, map_neg,
      zero_add, add_zero, ← sub_eq_add_neg] at l
    simpa using l
  have step2 (a b : Fin k) (h : a ≠ b) :
      X a.castSucc b.succ = X a.succ b.castSucc := by
    apply hinj
    have l := edge a b h
    simp only [mix, map_add, skew b.castSucc a.castSucc, skew b.castSucc a.succ,
      skew b.succ a.castSucc, skew b.succ a.succ, map_neg] at l
    apply sub_eq_zero.mp
    dsimp only
    rw [← l]
    abel
  have upper (n : ℕ) : ∀ i j : Fin (k+1),
      i.val ≤ j.val → j.val ≤ i.val + n → X i j = 0 := by
    induction n with
    | zero =>
      intro i j h e
      rw [show j = i from Fin.ext (by omega), diag]
    | succ n ih =>
      intro i j h e
      by_cases he : i = j
      · rw [he,diag]
      let a : Fin k := ⟨i.val,by omega⟩
      let b : Fin k := ⟨j.val-1,by omega⟩
      have hi : i = a.castSucc := rfl
      have hj : j = b.succ := Fin.ext (by simp [b]; omega)
      have ha : a.val = i.val := rfl
      have hb : b.val = j.val-1 := rfl
      rw [hi,hj]
      by_cases hab : a = b
      · rw [hab,step1]
      · rw [step2 a b hab]
        apply ih <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
  have hx (i j : Fin (k+1)) : X i j = 0 := by
    rcases le_total i.val j.val with h | h
    · exact upper j.val i j h (by omega)
    · rw [skew, upper i.val j i h (by omega), neg_zero]
  exact ⟨hx, fun i a => by rw [mix,hx,hx,map_zero,map_zero,add_zero]⟩

def left (H : Type) [AddCommGroup H] : (Fin 3 → H) →+ (Fin 3 → H) where
  toFun v := ![v 1,v 2,0]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' := by intro a b; funext i; fin_cases i <;> simp

def right (H : Type) [AddCommGroup H] : (Fin 3 → H) →+ (Fin 3 → H) where
  toFun v := ![v 1,0,v 0]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' := by intro a b; funext i; fin_cases i <;> simp

theorem commutator (H : Type) [AddCommGroup H] :
    Function.Injective (fun x => left H (right H x) - right H (left H x)) := by
  intro x y h
  have e₀ := congrFun h 0
  have e₁ := congrFun h 1
  have e₂ := congrFun h 2
  simp [left,right] at e₀ e₁ e₂
  funext i
  fin_cases i <;> assumption

end Path
end IntegralSlices
