module

public import SliceCore.Exceptional
public import SliceCore.Gap

/-! The transferred row is available one step later. The recurrence keeps one
bit to record when that row is available. It costs no additional shared labels. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Finset

theorem Covers.activate {I O J Q K P U H O' : Type}
    [Fintype I] [Fintype O] [Fintype J] [Fintype Q] [Fintype K] [Fintype P]
    [Fintype H] [Fintype O'] {V : Slice O I} {W : Slice P K} {X : Slice O' H}
    (h : Covers V J Q) (k : Active W X Q U) :
    Active (joined V W) X J U := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,E,hB⟩ := k
  refine ⟨mix A B,fun x => mix A (E x), fun T f => ?_⟩
  choose b hb ht using fun y : I =>
    hB (fun p u v => T p u (y,v)) (fun v x => f (y,v) x)
  choose z hz using fun (p : O') (a : P) => hA (fun u y => b y p u a)
  refine ⟨fun p j o => z p o.2 j o.1,?_,?_⟩
  · rintro p u ⟨y,v⟩
    exact (relay V W A B (z p) (fun y => b y p) (hz p) u y v).trans (hb y p u v)
  · rintro ⟨y,v⟩ x
    rw [← ht y v x]
    unfold bonus
    exact sum_congr rfl fun a _ => sum_congr rfl fun p _ =>
      congrArg (· * X p a x) (relay V W A (E a) (z p) (fun y => b y p) (hz p) () y v)

namespace Three

def advance (s : ℕ × Bool) : ℕ × Bool :=
  (grow 1 true s.1 + (if s.2 then 1 else 0), decide (s.1%3 = 1))

def state (m N : ℕ) (s : ℕ × Bool) : Prop :=
  2 ≤ s.1 ∧ if s.2 then Active (words V N) V (Fin m) (Fin s.1)
    else Rect (words V N) m s.1

theorem begin_active {q : ℕ} (hq : 2 ≤ q) (he : q%3 = 1) :
    Active V V (Fin q) (Fin (grow 1 true q)) := by
  let a := (q-4)/3
  have e : 4+a*3 = q := by unfold a; omega
  have t : 6+a*5 = grow 1 true q := by
    have b : q%(1+2) = 1 := he
    simp only [grow,ite_true,b]
    change 6+a*5 = q/3*5+1
    omega
  have r := active_group a
  rw [e,t] at r
  exact r

theorem change_state {m N : ℕ} {s : ℕ × Bool} (h : state m N s) :
    state m (N+1) (advance s) := by
  rcases s with ⟨q,t⟩
  obtain ⟨hq,hh⟩ := h
  have ge := grow_ge (d := 1) le_rfl true q hq
  refine ⟨le_trans ge (Nat.le_add_right _ _),?_⟩
  by_cases e : q%3 = 1
  · have a := begin_active hq e
    cases t <;> simp only [advance,decide_eq_true e,ite_true,Bool.false_eq_true,ite_false,
      add_zero] at hh ⊢
    · exact (Covers.activate hh a).relabel _ _ (flip_word V N)
    · exact carry_step hh a
  · have a := plain q hq
    cases t <;> simp only [advance,decide_eq_false e,ite_true,Bool.false_eq_true,ite_false,
      add_zero] at hh ⊢
    · exact (Rect.compose hh a).relabel _ _ (flip_word V N)
    · exact carry_close hh a

theorem output {m N : ℕ} (hm : 2 ≤ m)
    (he : 3^N ≤ (advance^[N] (m,false)).1) : Realizes 1 true N m := by
  have inv (n : ℕ) : state m n (advance^[n] (m,false)) := by
    induction n with
    | zero => exact ⟨hm,Rect.zeroPower V m⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact change_state ih
  have h := (inv N).2
  split at h
  · obtain ⟨A,_,hA⟩ := h
    have z : O := ⟨s(1,1),by simp⟩
    have a : Rect (words V N) m (advance^[N] (m,false)).1 := by
      refine ⟨A,fun T => ?_⟩
      obtain ⟨y,hy,_⟩ := hA (fun _ => T) 0
      exact ⟨y z,hy z⟩
    exact a.realize he
  · exact h.realize he

theorem through_eleven (N : ℕ) (h : 1 ≤ N) (k : N ≤ 11) :
    Realizes 1 true N (ceiling 1 true N) := by
  apply output <;> interval_cases N <;> decide +kernel

end Three
end IntegralSlices
