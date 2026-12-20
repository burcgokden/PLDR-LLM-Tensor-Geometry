module

public import PLDRGeometry.Transfer
public import PLDRGeometry.RecordedPairs

@[expose] public section

/-! Worked examples and identities used outside the numbered proofs. -/
noncomputable section
open Finset
namespace PLDR

def original : Unit → Fin 2 → ℝ := fun _ => ![0,1]
def translated : Unit → Fin 2 → ℝ := fun _ => ![1,2]

/-- Same unanchored geometry, different normalized input, identical output
under a constant residual map. -/
theorem translation {ε : ℝ} (he : 0 < ε) :
    let D := gram original
    let E := gram translated
    let U := normalized ε (fun _ => 1) (fun _ => 0)
    delta D = delta E ∧ delta D 0 1 = 1 ∧ U D ≠ U E ∧
      ∃ φ : (Fin 2 → ℝ) → Fin 2 → ℝ, φ ∘ U D = φ ∘ U E := by
  refine ⟨?_,?_,?_,⟨fun _ _ => 0,rfl⟩⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [delta,gram,original,translated]
  · norm_num [delta,gram,original]
  · intro h
    obtain ⟨c,hc⟩ := (gram_fiber he (γ := fun _ => 1) (fun _ => one_ne_zero)
      (fun _ => 0) original translated).1.mp h
    have h₁ := hc 0 0
    have h₂ := hc 0 1
    norm_num [original,translated,gram] at h₁ h₂
    linarith

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

/-- Two missing gains can hide a nonzero pair distance, in any width. -/
theorem two_zero_gains [DecidableEq I] (i j : I) (hij : i ≠ j)
    (ε : ℝ) (γ β : I → ℝ) (hi : γ i = 0) (hj : γ j = 0) :
    ∃ Q R : Unit → I → ℝ,
      normalized ε γ β (gram Q) = normalized ε γ β (gram R) ∧
      delta (gram Q) i j = 0 ∧ delta (gram R) i j = 4 := by
  let v (k : I) := (if k = i then (1:ℝ) else 0) - (if k = j then 1 else 0)
  let Q : Unit → I → ℝ := fun _ _ => 0
  let R : Unit → I → ℝ := fun _ => v
  have hz (a : I) : mean (gram R a) = 0 := by
    simp only [mean, gram, R, Fintype.sum_unique, ← mul_sum]
    simp [v, sum_sub_distrib]
  refine ⟨Q,R,?_,?_,?_⟩
  · funext a b
    by_cases bi : b = i
    · subst b; simp [normalized, normalize, hi]
    by_cases bj : b = j
    · subst b; simp [normalized, normalize, hj]
    have hz' (a : I) : mean (gram Q a) = 0 := by simp [mean, gram, Q]
    simp only [normalized, normalize, radial, center, hz, hz']
    simp [gram,Q,R,v,bi,bj]
  · simp [delta,gram,Q]
  · norm_num [delta,gram,R,v,hij,hij.symm]

def appendConstant (Q : S → I → ℝ) (c : ℝ) : Option S → I → ℝ
  | none => fun _ => Real.sqrt c
  | some t => Q t

theorem appended_row [Nonempty I] (Q : S → I → ℝ) {c : ℝ} (hc : 0 < c)
    (γ β : I → ℝ) (ε : ℝ) :
    normalized ε γ β (gram (appendConstant Q c)) = normalized ε γ β (gram Q) := by
  have hm (i j : I) : gram (appendConstant Q c) i j = gram Q i j + c := by
    simp only [gram,Fintype.sum_option,appendConstant,← pow_two,Real.sq_sqrt hc.le]
    ring
  funext i j
  have h := (center_eq_iff _ _).mpr (show ∃ b : ℝ, ∀ j,
      gram (appendConstant Q c) i j = gram Q i j + b from ⟨c,hm i⟩)
  simp only [normalized,normalize,h]

theorem shift_invariant [Nonempty I] (X : I → J → ℝ) (v : J → ℝ) :
    energy (fun i j => X i j + v j) = energy X := by
  have he : centerRows (fun i j => X i j + v j) = centerRows X := by
    funext i j
    exact congrFun ((center_eq_iff (fun a => X a j) (fun a => X a j + v j)).mpr
      ⟨v j,fun _ => rfl⟩).symm i
  unfold energy
  rw [he]

theorem last_gain [Nonempty I] (Y : I → J → ℝ) (γ β : J → ℝ) :
    energy (fun a j => Y a j * γ j + β j) =
      ∑ j, γ j^2 * sq (center fun a => Y a j) := by
  rw [shift_invariant (fun a j => Y a j * γ j) β]
  unfold energy frobSq sq
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [centerRows,center,mean,← sum_mul]
  ring

omit [Fintype J] in
theorem readout_defect (f : (I → J → ℝ) → I → J → ℝ) (X M : I → J → ℝ) (i : I) (j : J) :
    centerRows (f X) i j =
      centerRows (fun a b => f X a b - f M a b) i j + centerRows (f M) i j := by
  simp only [centerRows,center_sub,sub_add_cancel]

theorem cache_pairs [LinearOrder I] (w : I → ℝ) (hw : ∑ i, w i = 1)
    (G : I → J → ℝ) (c : J → ℝ) :
    (∑ i, w i * distSq (G i) c) =
      (∑ i, ∑ j ∈ univ.filter (i < ·), w i * w j * distSq (G i) (G j)) +
        distSq (fun k => ∑ i, w i * G i k) c := by
  rw [cache_risk w hw G c, unordered (fun i j => w i * w j * distSq (G i) (G j))]
  · ring
  · intro i j
    rw [mul_comm (w i) (w j)]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  · intro i
    simp [distSq,sq]

theorem step_energy (Z Δ : I → J → ℝ) :
    frobSq (fun i j => Z i j + Δ i j) - frobSq Z =
      2 * (∑ i, ∑ j, Z i j * Δ i j) + frobSq Δ := by
  simp only [frobSq,sq,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Two equal inputs have outputs 1 and -1. It suffices to retain the
first coordinate, since the other two vanish in the three-row example. -/
theorem recorded_conflict :
    let u : Fin 3 → Unit → ℝ := fun i _ => if i = 2 then 1 else 0
    let a : Fin 3 → Unit → ℝ := fun i _ => if i = 0 then 1 else if i = 1 then -1 else 0
    ∀ b : ℝ, 0 ≤ b → ¬ (∀ i j, distSq (a i) (a j) ≤ b * distSq (u i) (u j)) := by
  intro u a b hb h
  have hh := ((recorded_bound_iff u a hb).mp h).2 0 1
  have hn : (0 : Fin 3) ≠ 2 := by decide
  have ht : (1 : Fin 3) ≠ 2 := by decide
  norm_num [u, a, distSq, sq, hn, ht] at hh

/-- Squared distances for the 64-coordinate example and the sum from
63 copies of the output gap. This identity holds at any real scale. -/
theorem recorded_scale64 (h : ℝ) :
    let du := distSq (fun k : Fin 64 => if k = 0 then 2*h else 0) (fun _ => 0)
    let da := distSq (fun _ : Fin 64 => h) (fun _ => 0)
    du = (2*h)^2 ∧ da = (8*h)^2 ∧ da = 16*du ∧ 63*da/64 = 63*h^2 := by
  intro du da
  have hu : du = (2*h)^2 := by simp [du, distSq, sq, ite_pow]
  have ha : da = (8*h)^2 := by
    simp [da, distSq, sq]
    ring
  rw [hu, ha]
  exact ⟨rfl, rfl, by ring, by ring⟩

/-- The first two pairs tie for the diameter on the stored integer rows. -/
theorem diameter_tie_85 :
    distSq ![(0:ℝ),0,0] ![7,6,0] = 85 ∧
    distSq ![(0:ℝ),0,0] ![9,-2,0] = 85 ∧
    distSq ![(7:ℝ),6,0] ![9,-2,0] = 68 := by
  norm_num [distSq, PLDR.sq, Fin.sum_univ_succ]

omit [Fintype I] in
/-- The row Gram of a scaled segment is independent of the direction r
when its squared length is two. The identity is entrywise over the reals. -/
theorem scaled_segment (t : ℝ) (u : I → ℝ) (r : J → ℝ)
    (hr : ∑ j, (r j)^2 = 2) (i k : I) :
    (∑ j, (t*u i*r j)*(t*u k*r j)) = 2*t^2*u i*u k := by
  calc
    _ = (t^2*u i*u k) * ∑ j, (r j)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hr]; ring

/-- Subtracting c from the response and the free intercept preserves
the weighted squared loss for any fixed slope contribution z and penalty. -/
theorem shifted_loss (w y z : I → ℝ) (a c penalty : ℝ) :
    (∑ i, w i * ((a-c)+z i-(y i-c))^2) + penalty =
    (∑ i, w i * (a+z i-y i)^2) + penalty := by
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- Equal weights on the two observations (-1,0) and (1,1).
Only the slope b is penalized. -/
theorem ridge_square (a b x : ℝ) (h : 0 ≤ x) :
    (a-b)^2/2 + (a+b-1)^2/2 + x*b^2 =
      (a-1/2)^2 + (1+x)*(b-1/(2*(1+x)))^2 + x/(4*(1+x)) := by
  have h₁ : 1+x ≠ 0 := by linarith
  field_simp
  ring

/-- Fraction of the baseline squared error removed at the minimizing slope. -/
theorem balanced_gain (x : ℝ) (h : 0 ≤ x) :
    let b := (1/2)/(1+x)
    1 - ((1/2 - b)^2 / (1/4)) = 1 - (x/(1+x))^2 := by
  dsimp only
  have h₁ : 1+x ≠ 0 := by linarith
  field_simp
  ring

end PLDR
