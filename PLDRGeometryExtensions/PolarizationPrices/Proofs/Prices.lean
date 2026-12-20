module
public import Proofs.Matching

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open scoped Classical
open Real

abbrev Tri (A B C : Type) := A → B → C → ℝ

def support (F : Tri A B C) (x : E → A) (y : E → B) (z : E → C) :=
  ∀ i j k, F i j k ≠ 0 ↔ ∃ r, x r = i ∧ y r = j ∧ z r = k

def power (F : Tri A B C) (n : ℕ) :
    Tri (Fin n → A) (Fin n → B) (Fin n → C) :=
  fun i j k => ∏ l, F (i l) (j l) (k l)

def wires (F : Tri A B C) (X Y Z : Type) :
    Tri (A × Z × Y) (B × Z × X) (C × Y × X) :=
  fun i j k => if i.2.1 = j.2.1 ∧ i.2.2 = k.2.1 ∧ j.2.2 = k.2.2 then F i.1 j.1 k.1 else 0

/-- The local laws used of a calibrated price on three sites, measured in natural
logarithmic units. The wire joining sites i,j costs the sum of their coefficients. -/
structure Price (a b c : ℝ) where
  H : {I J L : Type} → Tri I J L → ℝ
  positive : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  power_law : ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (F : Tri I J L) (n : ℕ), H (power F n) = n * H F
  select : ∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (F : Tri I J L) (p : U → I) (q : V → J) (r : W → L),
      H (fun i j k => F (p i) (q j) (r k)) ≤ H F
  diagonal : ∀ {I : Type} [Fintype I] [Nonempty I] (F : Tri I I I),
    (∀ i j k, F i j k ≠ 0 ↔ i = j ∧ i = k) → H F = (a+b+c)*log (Fintype.card I)
  attach : ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (F : Tri I J L) (_hf : ∃ i j k, F i j k ≠ 0)
    (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z],
    H (wires F X Y Z) = H F + (b+c)*log (Fintype.card X) + (a+c)*log (Fintype.card Y) +
      (a+b)*log (Fintype.card Z)
  local_maps : ∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (F : Tri I J L) (P : Matrix U I ℝ) (Q : Matrix V J ℝ) (R : Matrix L W ℝ),
    H (fun u v w => ∑ l, (∑ i, ∑ j, P u i * Q v j * F i j l) * R l w) ≤ H F

variable {x : E → A} {y : E → B} {z : E → C} {F : Tri A B C} {a b c : ℝ}

lemma support.powered (h : support F x y z) (n : ℕ) :
    support (power F n) (copies x n) (copies y n) (copies z n) := by
  intro i j k
  rw [power,prod_ne_zero_iff]
  constructor
  · intro he
    choose r hx hy hz using fun l => (h _ _ _).mp (he l (mem_univ _))
    exact ⟨r,funext hx,funext hy,funext hz⟩
  · rintro ⟨r,rfl,rfl,rfl⟩ l _
    exact (h _ _ _).mpr ⟨r l,rfl,rfl,rfl⟩

variable [Fintype A] [Fintype B] [Fintype C]

lemma induced_price (P : Price a b c) (h : support F x y z) (s : Finset E) (hs : s.Nonempty)
    (hi : induced x y z s) : (a+b+c)*log s.card ≤ P.H F := by
  have _ := hs.to_subtype
  have hp := P.select F (fun i : ↥s => x i.val) (fun j : ↥s => y j.val) (fun k : ↥s => z k.val)
  rw [P.diagonal _ ?_,Fintype.card_coe] at hp
  · exact hp
  · intro i j k
    rw [h]
    constructor
    · rintro ⟨r,hx,hy,hz⟩
      obtain ⟨e,f,g⟩ := hi _ i.property _ j.property _ k.property r hx hy hz
      exact ⟨Subtype.ext (e.symm.trans f),Subtype.ext (e.symm.trans g)⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,rfl,rfl,rfl⟩

lemma absorb {H w l d e : ℝ} (hw : 0 ≤ w)
    (h : ∀ n : ℕ, w*(n*e - 4*√(l+n*d) - (log 288 + l + n*d)) ≤ n*H)
    (hl : 0 ≤ l) (hd : 0 ≤ d) : w*(e-d) ≤ H := by
  have hs (δ : ℝ) (hδ : 0 < δ) : w*(e-d) ≤ H+w*δ*d := by
    by_contra! hn
    have he : 0 < w*(e-d) - (H+w*δ*d) := sub_pos.mpr hn
    obtain ⟨n,hN⟩ := exists_nat_gt ((w*(4/δ + δ*l + log 288 + l))/(w*(e-d) - (H+w*δ*d)))
    rw [div_lt_iff₀ he] at hN
    have hx : 4*√(l+n*d) ≤ 4/δ+δ*(l+n*d) := by
      have ht : 0 ≤ l+(n:ℝ)*d := by positivity
      have eq := Real.sq_sqrt ht
      rw [← sub_le_iff_le_add,le_div_iff₀ hδ]
      linarith only [sq_nonneg (δ*√(l+n*d)-2),congrArg (fun t => δ^2*t) eq]
    linarith only [hN,h n,mul_le_mul_of_nonneg_left hx hw]
  have ht : Tendsto (fun t : ℝ => H+w*t*d) (𝓝[>] 0) (𝓝 H) := by
    have hf : Continuous (fun t : ℝ => H+w*t*d) := by fun_prop
    simpa using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact hs t ht'

variable [Fintype E] [Nonempty E]

lemma degree_price (P : Price a b c) (h : support F x y z) (ht : Tight x y z)
    {D : ℕ} (hd : 0 < D)
    (hx : ∀ u, degree x u ≤ D) (hy : ∀ v, degree y v ≤ D) (hz : ∀ w, degree z w ≤ D) :
    (a+b+c)*(log (Fintype.card E) - log D) ≤ P.H F := by
  obtain ⟨L,hL,hm⟩ := matching ht hd hx hy hz
  have hw := add_nonneg (add_nonneg P.positive.1 P.positive.2.1) P.positive.2.2
  apply absorb hw (l:=log L) _ (log_nonneg (by exact_mod_cast hL)) (log_nonneg (by exact_mod_cast hd))
  intro n
  obtain ⟨s,hs,he⟩ := hm n
  have he' : 0 < (Fintype.card E:ℝ)^n *
      exp (-4*√(log (L*(D:ℝ)^n))) := by positivity
  have hsn : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul] at he
    exact he'.not_ge he
  have hsp : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hsn).ne'
  have hl := Real.log_le_log he' he
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,
    log_mul hsp (by positivity),log_mul (by norm_num : (288:ℝ) ≠ 0) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at hl
  have hh := induced_price P (h.powered n) s hsn hs
  rw [P.power_law] at hh
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hl]) hw) hh

end PLGAPrice
