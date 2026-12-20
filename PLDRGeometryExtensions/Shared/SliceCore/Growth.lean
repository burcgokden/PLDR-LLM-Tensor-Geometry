module

public import SliceCore.OddCentered
public import SliceCore.Even
public import SliceCore.Extend

/-! An explicit growth function for iterating integer rectangles. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
variable {d m : ℕ}

theorem ordinary_growth (hm : 2 ≤ m) : Rect (block d false) m (m*(d+3)/2) := by
  by_cases h : m % 2 = 0
  · have e : m/2*2 = m := by omega
    have eq : m/2*(d+3) = m*(d+3)/2 := by
      rw [← Nat.mul_div_cancel (m/2*(d+3)) (by decide : 0 < 2),Nat.mul_right_comm,e]
    simpa only [e,eq] using (pair_ordinary d).scale (m/2)
  by_cases hw : (d+2)%2 = 1
  · let k := (d+2)/2
    have eq : d+2 = 2*k+1 := by unfold k; omega
    rw [show d+3 = (k+1)*2 by omega,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact odd_step d k m eq hm
  let k := d/2
  have eq : d+2 = 2*(k+1) := by unfold k; omega
  let a := (m-3)/2
  have e : 3+a*2 = m := by unfold a; omega
  have q : 3*(k+1)+1+a*(d+3) = m*(d+3)/2 := by
    rw [← e,Nat.add_mul,Nat.mul_right_comm a 2]
    omega
  simpa only [e,q] using (Path.even_triple d k eq).add ((pair_ordinary d).scale a)

/-- For fewer than a full group of labels, the last odd group in even
widths can cost one more row. -/
def partialRows (d m : ℕ) : ℕ :=
  if m ≤ 1 then m else m*(d+3)/2 -
    (if (d+2)%2 = 0 ∧ m%2 = 1 ∧ 5 ≤ m then 2 else 1)

def grow (d : ℕ) (c : Bool) (m : ℕ) : ℕ :=
  if c then m/(d+2)*count d true + partialRows d (m%(d+2))
  else m*(d+3)/2

theorem centered_even_labels (hd : 1 ≤ d) (hm : 2 ≤ m) (he : m%2 = 0) (hw : m ≤ d+2) :
    Rect (block d true) m (m*(d+3)/2-1) := by
  by_cases e : d = 1
  · have : m = 2 := by omega
    subst d; subst m
    exact pair_base 1 true
  let g := (m-2)/2
  have eq : 2*(g+1) = m := by unfold g; omega
  rw [← eq,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  convert pack (d := d) (g := g) (by omega) (by omega) using 1
  rw [show d+3 = (d+2)+1 by omega, Nat.mul_add]
  omega

theorem centered_odd_width (hm : 3 ≤ m) (he : m%2 = 1) (hw : m ≤ d+2) (ho : (d+2)%2 = 1) :
    Rect (block d true) m (m*(d+3)/2-1) := by
  let k := (d-1)/2
  let g := (m-3)/2
  have eq : 3+2*g = m := by unfold g; omega
  have ew : d+2 = 2*(k+1)+1 := by unfold k; omega
  rw [← eq,show d+3 = (k+2)*2 by omega, ← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact odd_pack ew (by omega)

theorem centered_full (hd : 1 ≤ d) : Rect (block d true) (d+2) (count d true) := by
  by_cases h : (d+2)%2 = 0
  · exact centered_even_labels hd (by omega) h le_rfl
  · exact centered_odd_width (by omega) (by omega) le_rfl (by omega)

theorem centered_partial (hd : 1 ≤ d) (hw : m < d+2) :
    Rect (block d true) m (partialRows d m) := by
  unfold partialRows
  split
  · interval_cases m
    · exact Rect.empty _ _
    · exact one_label d true
  by_cases h : m%2 = 0
  · rw [ite_eq_right (by omega)]
    exact centered_even_labels hd (by omega) h hw.le
  by_cases ho : (d+2)%2 = 1
  · rw [ite_eq_right (by omega)]
    exact centered_odd_width (by omega) (by omega) hw.le ho
  let k := d/2
  have eq : d-1+2 = 2*k+1 := by unfold k; omega
  have t := extend_ordinary (Path.triple (d-1) k eq)
  rw [show d-1+1 = d by omega] at t
  by_cases ht : m = 3
  · subst m; rw [ite_eq_right (by omega),show 3*(d+3)/2-1 = 3*(k+1) by omega]
    exact t
  rw [ite_eq_left (by omega)]
  have r := centered_even_labels (m := m-3) hd (by omega) (by omega) (by omega)
  have mx : (m-3)*(d+3) + 3*(d+3) = m*(d+3) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have l : 2 ≤ (m-3)*(d+3) := by
    exact le_trans (by decide : 2 ≤ 2*3) (Nat.mul_le_mul (by omega) (by omega))
  have par : 2 ∣ (m-3)*(d+3) := dvd_mul_of_dvd_left (by omega) _
  have e : 3*(k+1)+((m-3)*(d+3)/2-1) = m*(d+3)/2-2 := by omega
  simpa only [show 3+(m-3) = m by omega,e] using t.add r

theorem grows (d : ℕ) (c : Bool) (hd : 1 ≤ d) (m : ℕ) (hm : 2 ≤ m) :
    Rect (block d c) m (grow d c m) := by
  cases c
  · exact ordinary_growth hm
  · have h := ((centered_full hd).scale (m/(d+2))).add
      (centered_partial hd (Nat.mod_lt m (by omega)))
    rwa [Nat.div_add_mod' m (d+2)] at h

end IntegralSlices
