module

public import SliceCore.RelayPair
public import SliceCore.SevenData
public import SliceCore.SevenCube
public import SliceCore.Nineteen

/-! Arithmetic regions where no extra label is needed. -/
@[expose] public section
noncomputable section
namespace IntegralSlices

def transferStep (d : ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  (boost d true s.1 + (if s.2 then 1 else 0),
    decide (4 ≤ s.1 ∧ boost d true s.1 = d+2+boost d true (s.1-2)))

def transferFits (d N : ℕ) : Prop :=
  2 ≤ d ∧ 2 ≤ ceiling d true N ∧
  (d+2)^N ≤ ((transferStep d)^[N] (ceiling d true N,false)).1

variable {d m N : ℕ}

private def usable (d m N : ℕ) (s : ℕ × Bool) : Prop :=
  2 ≤ s.1 ∧ if s.2 then Active (words (block d true) N) (block d true) (Fin m) (Fin s.1)
    else Rect (words (block d true) N) m s.1

private theorem transition (hd : 2 ≤ d) {s : ℕ × Bool} (h : usable d m N s) :
    usable d m (N+1) (transferStep d s) := by
  rcases s with ⟨q,t⟩
  obtain ⟨hq,hh⟩ := h
  have ge := boost_ge (d := d) (by omega) true q hq
  refine ⟨le_trans ge (Nat.le_add_right _ _),?_⟩
  by_cases e : 4 ≤ q ∧ boost d true q = d+2+boost d true (q-2)
  · have a := RelayPair.active hd (boosted (d := d) (by omega) true (q-2) (by omega))
    rw [show 2+(q-2) = q by omega,← e.2] at a
    cases t <;> simp only [transferStep,decide_eq_true e,ite_true,Bool.false_eq_true,ite_false,
      add_zero] at hh ⊢
    · exact (Covers.activate hh a).relabel _ _ (flip_word _ N)
    · exact carry_step hh a
  · have a := boosted (d := d) (by omega) true q hq
    cases t <;> simp only [transferStep,decide_eq_false e,ite_true,Bool.false_eq_true,ite_false,
      add_zero] at hh ⊢
    · exact (Rect.compose hh a).relabel _ _ (flip_word _ N)
    · exact carry_close hh a

theorem transfer_exact (hf : transferFits d N) : Realizes d true N (ceiling d true N) := by
  obtain ⟨hd,hm,he⟩ := hf
  let q := ceiling d true N
  have inv (n : ℕ) : usable d q n ((transferStep d)^[n] (q,false)) := by
    induction n with
    | zero => exact ⟨hm,Rect.zeroPower _ q⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact transition hd ih
  have h := (inv N).2
  split at h
  · obtain ⟨A,_,hA⟩ := h
    have z : Slot d true := ⟨s(1,1),by simp⟩
    have a : Rect (words (block d true) N) q ((transferStep d)^[N] (q,false)).1 := by
      refine ⟨A,fun T => ?_⟩
      obtain ⟨y,hy,_⟩ := hA (fun _ => T) 0
      exact ⟨y z,hy z⟩
    exact a.realize he
  · exact h.realize he

theorem width16 : Realizes 14 true 3 (ceiling 14 true 3) := by
  let V := block 14 true
  have a : Rect (words V 1) 7 59 := Seven.W16.seven.step (.zeroPower V _)
  have b : Rect (words V 2) 7 496 :=
    (a.compose (boosted (d := 14) (by decide) true 59 (by decide))).relabel _ _ (flip_word _ 1)
  have e := (b.compose (boosted (d := 14) (by decide) true 496 (by decide))).relabel _ _ (flip_word _ 2)
  exact Rect.realize e (by decide +kernel)

theorem width18 : Realizes 16 true 3 (ceiling 16 true 3) := by
  let V := block 16 true
  have a : Rect (words V 1) 7 66 := Seven.W18.seven.step (.zeroPower V _)
  have b : Rect (words V 2) 7 623 :=
    (a.compose (boosted (d := 16) (by decide) true 66 (by decide))).relabel _ _ (flip_word _ 1)
  have e := (b.compose (boosted (d := 16) (by decide) true 623 (by decide))).relabel _ _ (flip_word _ 2)
  exact Rect.realize e (by decide +kernel)

theorem cube_exact (hd : 1 ≤ d) (c : Bool) :
    Realizes d c 3 (ceiling d c 3) := by
  by_cases h : 3*2^3 ≤ d+2
  · exact wide_exact c h
  have : d ≤ 21 := by omega
  cases c
  · interval_cases d <;> exact (exact_of_fits hd (by decide +kernel)).mpr le_rfl
  · interval_cases d <;>
      first | exact Nineteen.three | exact SevenCube.three | exact width16 | exact width18 | exact Three.three | exact Four.three | exact RelayPair.five_cube
            | exact (exact_of_fits hd (by decide +kernel)).mpr le_rfl

def exactRange (d : ℕ) (c : Bool) (N : ℕ) : Prop :=
  N ≤ 3 ∨ ceiling d c N = 2^N ∨ fits d N c ∨
  (c = false ∧ (d+2)%2 = 1) ∨
  (c = true ∧ (transferFits d N ∨
    (d = 1 ∧ (N ≤ 11 ∨ (2 ≤ ceiling 1 true N ∧
      3^N ≤ (Three.advance^[N] (ceiling 1 true N,false)).1)))))

theorem covered_exact {c : Bool} (hd : 1 ≤ d) (h : exactRange d c N) :
    Realizes d c N (ceiling d c N) := by
  rcases h with h|h|h|⟨rfl,h⟩|⟨rfl,h|⟨rfl,h|⟨ha,hb⟩⟩⟩
  · by_cases hn : N = 3
    · subst N; exact cube_exact hd c
    · exact first_two hd (by omega) c
  · rw [h]; exact repeated_cover _ _ _
  · exact (exact_of_fits hd h).mpr le_rfl
  · exact (odd_exact d ((d+2)/2) N _ (by omega)).mpr le_rfl
  · exact transfer_exact h
  · by_cases hn : 1 ≤ N
    · exact centered_small N hn h
    · exact first_two hd (by omega) _
  · exact Three.output ha hb

end IntegralSlices
