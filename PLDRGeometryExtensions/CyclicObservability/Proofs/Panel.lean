module

public import Proofs.Response

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-! Finite algebra behind a minimal panel. A column a receives moments at
the t+1 cyclic successors of a. Invertible windows suffice. One specialization
uses distinct real nodes. Proofs.Analytic and Proofs.Visibility establish
the transfer argument from a rescaled limit. -/
noncomputable section
namespace PLDR.Panel
open Matrix PLDR.Wires

theorem call_bound (t k : ℕ) (ht : 2 ≤ t) :
    (2*t)*(2*t+1)/2 - 1 ≤ k*(2*t) ↔ t+1 ≤ k := by
  have e : (2*t)*(2*t+1)/2 = t*(2*t+1) := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [e]
  constructor
  · intro h
    by_contra! hlt
    have hm := Nat.mul_le_mul_right (2*t) (show k ≤ t by omega)
    have hh : t*(2*t+1) ≤ k*(2*t) + 1 := by omega
    nlinarith
  · intro h
    have hm := Nat.mul_le_mul_right (2*t) h
    exact le_trans (Nat.sub_le _ _) (by nlinarith)

section
variable {t d : ℕ} [NeZero d]

def pick (a : ZMod d) (j : Fin (t+1)) : ZMod d := a + ((j.val + 1 : ℕ) : ZMod d)

def moment (x : ZMod d → ℝ) (R : Mat (ZMod d)) (a : ZMod d) (p : Fin (t+1)) : ℝ :=
  ∑ j : Fin (t+1), R (pick a j) a * x (pick a j) ^ p.val

/-- The selected columns of the probe matrix form a square Vandermonde. -/
theorem selected_zero (ht : t+1 < d) (x : ZMod d → ℝ) (hx : Function.Injective x)
    (R : Mat (ZMod d)) (hz : ∀ a (p : Fin (t+1)), moment x R a p = 0)
    (i a : ZMod d) (h₁ : 0 < (i-a).val) (h₂ : (i-a).val ≤ t+1) : R i a = 0 := by
  have hp : Function.Injective (pick (t := t) a) := by
    intro j k h
    have eq := congrArg ZMod.val (add_left_cancel (show a + _ = a + _ from h))
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at eq
    exact Fin.ext (by omega)
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun j => R (pick a j) a) (hx.comp hp) (hz a)
  let j : Fin (t+1) := ⟨(i-a).val-1, by omega⟩
  have he : pick a j = i := by
    change a + (((i-a).val-1+1 : ℕ) : ZMod d) = i
    rw [Nat.sub_add_cancel h₁, ZMod.natCast_zmod_val, add_sub_cancel]
  simpa only [he, Pi.zero_apply] using congrFun hv j

/-- Offsets t and t+1 are selected in both directions. Their difference
propagates equality of row means to each successive site. -/
theorem common_means (ht : t+1 < d) (loD : 2*t ≤ d) (hiD : d ≤ 2*t+1)
    (L : Mat (ZMod d)) (hs : Lᵀ = L)
    (u : ZMod d → ℝ)
    (sel : ∀ i a : ZMod d, 0 < (i-a).val → (i-a).val ≤ t+1 → L i a = u i) :
    ∀ i : ZMod d, u i = u 0 := by
  have link (a : ZMod d) (k : ℕ) (lo : t ≤ k) (hi : k ≤ t+1) : u (a+k) = u a := by
    have h : (a + k - a).val = k := by
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    have hn : NeZero (a + k - a) := ⟨fun eq => by
      have := (ZMod.val_eq_zero _).mpr eq
      omega⟩
    have hr : (a - (a+k)).val = d-k := by
      rw [← neg_sub, ZMod.val_neg_of_ne_zero, h]
    rw [← sel (a+k) a (by omega) (by omega), ← sel a (a+k) (by omega) (by omega)]
    exact congrArg (fun Z => Z a (a+k)) hs
  have step (a : ZMod d) : u (a+1) = u a := by
    rw [← link (a+1) t le_rfl (by omega), ← link a (t+1) (by omega) le_rfl]
    congr 1
    push_cast
    abel
  intro i
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective i
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, step, ih]

/-- Zero entries on the selected cyclic windows force a zero quotient direction. -/
theorem selected_kernel (ht : t+1 < d) (loD : 2*t ≤ d) (hiD : d ≤ 2*t+1)
    (L : Mat (ZMod d)) (hs : Lᵀ = L)
    (hq : average (ZMod d) * L * average (ZMod d) = 0)
    (hz : ∀ i a : ZMod d, 0 < (i-a).val → (i-a).val ≤ t+1 →
      (L * (1 - average (ZMod d))) i a = 0) : L = 0 := by
  let u (i : ZMod d) := (∑ a, L i a) / (Fintype.card (ZMod d) : ℝ)
  let R := L * (1 - average (ZMod d))
  have entry (i a : ZMod d) : R i a = L i a - u i := by
    dsimp [R, u]
    rw [mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
    simp only [average, of_apply, mul_one_div, ← Finset.sum_div]
  have sel (i a : ZMod d) (hp : 0 < (i-a).val) (hl : (i-a).val ≤ t+1) : L i a = u i := by
    have h : R i a = 0 := hz i a hp hl
    rwa [entry, sub_eq_zero] at h
  have common := common_means ht loD hiD L hs u sel
  have off (i a : ZMod d) (hne : i ≠ a) : R i a = 0 := by
    have hn : NeZero (i-a) := ⟨sub_ne_zero.mpr hne⟩
    have hp := (ZMod.val_eq_zero (i-a)).not.mpr hn.out
    have hlt := (i-a).val_lt
    rw [entry, sub_eq_zero]
    by_cases h : (i-a).val ≤ t+1
    · exact sel i a (by omega) h
    · have hr : (a-i).val = d-(i-a).val := by rw [← neg_sub, ZMod.val_neg_of_ne_zero]
      have hsym : L i a = L a i := congrArg (fun Z => Z a i) hs
      rw [hsym, sel a i (by omega) (by omega), common a, common i]
  apply PLDR.Response.row_visibility L (average (ZMod d)) hs (by ext; rfl) hq
  ext i a
  change R i a = 0
  by_cases h : i = a
  · subst a
    have sum : (∑ j, R i j) = 0 := by
      simp only [entry, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, u]
      have hc : (Fintype.card (ZMod d) : ℝ) ≠ 0 := by positivity
      rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hc, sub_self]
    rw [Finset.sum_eq_single i (fun b _ hb => off i b hb.symm) (by simp)] at sum
    exact sum
  · exact off i a h

/-- A probe array with injective selected square windows suffices in either parity.
The window hypothesis is checked separately for each proposed family. -/
theorem window_kernel (ht : t+1 < d) (loD : 2*t ≤ d) (hiD : d ≤ 2*t+1)
    (V : Matrix (Fin (t+1)) (ZMod d) ℝ)
    (win : ∀ a : ZMod d, ∀ z : Fin (t+1) → ℝ,
      (∀ p, ∑ j, V p (pick a j) * z j = 0) → z = 0)
    (L : Mat (ZMod d)) (hs : Lᵀ = L)
    (hq : average (ZMod d) * L * average (ZMod d) = 0)
    (hz : ∀ (a : ZMod d) p, ∑ j : Fin (t+1),
      V p (pick a j) * (L * (1 - average (ZMod d))) (pick a j) a = 0) : L = 0 := by
  apply selected_kernel ht loD hiD L hs hq
  intro i a h₁ h₂
  let j : Fin (t+1) := ⟨(i-a).val-1, by omega⟩
  have he : pick a j = i := by
    change a + (((i-a).val-1+1 : ℕ) : ZMod d) = i
    rw [Nat.sub_add_cancel h₁, ZMod.natCast_zmod_val, add_sub_cancel]
  have h := win a (fun k => (L * (1 - average (ZMod d))) (pick a k) a) (hz a)
  simpa only [he, Pi.zero_apply] using congrFun h j

/-- If all cyclic moments vanish for a symmetric quotient direction,
then the direction itself is zero. -/
theorem cyclic_kernel (ht : t+1 < d) (loD : 2*t ≤ d) (hiD : d ≤ 2*t+1)
    (x : ZMod d → ℝ) (hx : Function.Injective x)
    (L : Mat (ZMod d)) (hs : Lᵀ = L)
    (hq : average (ZMod d) * L * average (ZMod d) = 0)
    (hz : ∀ a (p : Fin (t+1)), moment x (L * (1 - average (ZMod d))) a p = 0) : L = 0 := by
  exact selected_kernel ht loD hiD L hs hq (selected_zero ht x hx _ hz)

end

abbrev Site (t : ℕ) := ZMod (2*t)
variable {t : ℕ} [NeZero (2*t)]

theorem patterned_kernel (ht : 2 ≤ t) (x : Site t → ℝ) (hx : Function.Injective x)
    (L : Mat (Site t)) (hs : Lᵀ = L)
    (hq : average (Site t) * L * average (Site t) = 0)
    (hz : ∀ a (p : Fin (t+1)), moment x (L * (1 - average (Site t))) a p = 0) : L = 0 := by
  exact cyclic_kernel (d := 2*t) (t := t) (by omega) (by omega) (by omega) x hx L hs hq hz

/-- A thin orthogonal factor can be removed without changing the column Gram. -/
theorem right_gram {O V F D : Type} [Fintype O] [Fintype V] [Fintype F]
    [DecidableEq V] (Q : Matrix O V ℝ) (R : Matrix V F ℝ) (H : Matrix F D ℝ)
    (hQ : Qᵀ * Q = 1) :
    (Q * (R * H))ᵀ * (Q * (R * H)) = (R * H)ᵀ * (R * H) := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]

theorem embedding_room (d : ℕ) (hd : 3 ≤ d) : d + (d / 2 + 1) ≤ 2 * d - 1 := by
  omega

section Anchor
open Finset
variable {I : Type} [Fintype I]
-- Every row averages entries drawn from the means, and contains the anchor mean.
theorem anchored_means (u : I → ℝ) (L : I → I → ℝ) (o : I)
    (hm : ∀ i, ∑ j, L i j = Fintype.card I * u i)
    (ha : ∀ i, L i o = u o)
    (hr : ∀ i j, ∃ k, L i j = u k) : ∀ i, u i = u o := by
  classical
  have aux (v : I → ℝ) (A : I → I → ℝ)
      (h : ∀ i, ∑ j, A i j = Fintype.card I * v i)
      (a : ∀ i, A i o = v o) (r : ∀ i j, ∃ k, A i j = v k) :
      ∀ i, v i ≤ v o := by
    obtain ⟨m, _, hmax⟩ := exists_max_image univ v ⟨o, mem_univ o⟩
    intro i
    apply le_trans (hmax i (mem_univ i))
    by_contra! gt
    have imp : ∑ j, A m j < ∑ _j : I, v m := by
      apply sum_lt_sum
      · intro j _
        obtain ⟨k, hk⟩ := r m j
        rw [hk]
        exact hmax k (mem_univ k)
      · exact ⟨o, mem_univ o, by rw [a]; exact gt⟩
    rw [h, sum_const, card_univ, nsmul_eq_mul] at imp
    exact (lt_irrefl _ imp)
  have low := aux (fun i => -u i) (fun i j => -L i j)
    (fun i => by rw [sum_neg_distrib, hm, mul_neg]) (fun i => congrArg Neg.neg (ha i))
    (fun i j => by obtain ⟨k,hk⟩ := hr i j; exact ⟨k,congrArg Neg.neg hk⟩)
  exact fun i => le_antisymm (aux u L hm ha hr i) (neg_le_neg_iff.mp (low i))

end Anchor

end PLDR.Panel

namespace PLDR.OddPanel
open Matrix PLDR.Wires

theorem call_bound (t k : ℕ) (ht : 1 ≤ t) :
    (2*t+1)*(2*t+2)/2 - 1 ≤ k*(2*t+1) ↔ t+1 ≤ k := by
  have e : (2*t+1)*(2*t+2)/2 = (2*t+1)*(t+1) := by
    rw [show 2*t+2 = (t+1)*2 by ring, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [e]
  constructor
  · intro h
    by_contra! hlt
    have hh := Nat.mul_le_mul_right (2*t+1) (show k ≤ t by omega)
    have hi : (2*t+1)*(t+1) ≤ k*(2*t+1) + 1 := by omega
    nlinarith
  · intro h
    have hh := Nat.mul_le_mul_right (2*t+1) h
    rw [mul_comm (2*t+1)]
    exact le_trans (Nat.sub_le _ _) hh

abbrev Site (t : ℕ) := ZMod (2*t+1)
variable {t : ℕ} [NeZero (2*t+1)]

theorem patterned_kernel (ht : 1 ≤ t) (x : Site t → ℝ) (hx : Function.Injective x)
    (L : Mat (Site t)) (hs : Lᵀ = L)
    (hq : average (Site t) * L * average (Site t) = 0)
    (hz : ∀ a (p : Fin (t+1)), Panel.moment x (L * (1 - average (Site t))) a p = 0) : L = 0 := by
  exact Panel.cyclic_kernel (d := 2*t+1) (t := t) (by omega) (by omega) (by omega) x hx L hs hq hz

end PLDR.OddPanel
