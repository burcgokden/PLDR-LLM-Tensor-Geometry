module

public import SliceCore.Extraction

/-! Rectangular recovery on the integral presentation. The middle dimension
of two consecutive rectangular maps is internal to the first input. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace IntegralSlices

abbrev Slice (O I : Type) := O → I → I → ℤ

variable {O I J Q O' I' J' Q' : Type}

def action [Fintype I] [Fintype J] [Fintype O] (V : Slice O I)
    (A : J → Q → I → ℤ) (z : J → O → ℤ) (u : Q) (y : I) : ℤ :=
  ∑ j, ∑ x, A j u x * ∑ o, V o x y * z j o

def Covers [Fintype I] [Fintype O] (V : Slice O I) (J Q : Type) [Fintype J] : Prop :=
  ∃ A : J → Q → I → ℤ, ∀ T : Q → I → ℤ, ∃ z : J → O → ℤ,
    ∀ u y, action V A z u y = T u y

def Rect [Fintype I] [Fintype O] (V : Slice O I) (m q : ℕ) : Prop :=
  Covers V (Fin m) (Fin q)

def block (d : ℕ) (c : Bool) : Slice (Slot d c) (Index d) :=
  fun b i j => if s(i,j) = b.val then 1 else 0

def words (V : Slice O I) (N : ℕ) : Slice (Fin N → O) (Fin N → I) :=
  fun b i j => ∏ n, V (b n) (i n) (j n)

def joined (V : Slice O I) (W : Slice O' I') : Slice (O × O') (I × I') :=
  fun b i j => V b.1 i.1 j.1 * W b.2 i.2 j.2

variable [Fintype I] [Fintype O] [Fintype J] [Fintype J']
  [Fintype I'] [Fintype O']
  {V : Slice O I} {W : Slice O' I'} {m q m' q' n : ℕ}

theorem Covers.labels (h : Covers V J Q) (e : J' ≃ J) : Covers V J' Q := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun j => A (e j),fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA T
  refine ⟨fun j => z (e j), fun u y => ?_⟩
  rw [← hz]
  exact Equiv.sum_comp e (fun j => ∑ x, A j u x * ∑ o, V o x y * z j o)

theorem Covers.rows (h : Covers V J Q) (e : Q' ↪ Q) : Covers V J Q' := by
  classical
  obtain ⟨A,hA⟩ := h
  refine ⟨fun j u => A j (e u),fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (Function.extend e T 0)
  refine ⟨z,fun u y => ?_⟩
  exact (hz (e u) y).trans (by rw [e.injective.extend_apply])

theorem Covers.rect [Fintype Q] (h : Covers V J Q)
    (hj : Fintype.card J = m) (hq : Fintype.card Q = q) : Rect V m q := by
  let a : Fin m ≃ J := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hj])
  let b : Fin q ≃ Q := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hq])
  exact (h.labels a).rows b.toEmbedding

theorem Rect.trim (h : Rect V m q) (hq : q' ≤ q) : Rect V m q' :=
  Covers.rows h (Fin.castLEEmb hq)

theorem Covers.relabel (h : Covers V J Q) (eo : O ≃ O') (ei : I ≃ I')
    (he : ∀ b x y, W (eo b) (ei x) (ei y) = V b x y) : Covers W J Q := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun j u x => A j u (ei.symm x),fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (fun u y => T u (ei y))
  refine ⟨fun j b => z j (eo.symm b),fun u y => ?_⟩
  obtain ⟨y,rfl⟩ := ei.surjective y
  rw [← hz]
  apply sum_congr rfl
  intro j _
  apply (Fintype.sum_equiv ei _ _ ?_).symm
  intro i
  simp only [Equiv.symm_apply_apply]
  congr 1
  apply Fintype.sum_equiv eo
  intro b
  rw [he, Equiv.symm_apply_apply]

theorem Covers.add (h : Covers V J Q) (k : Covers V J' Q') :
    Covers V (J ⊕ J') (Q ⊕ Q') := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  let D : J ⊕ J' → Q ⊕ Q' → I → ℤ :=
    Sum.elim (fun j => Sum.elim (A j) 0) (fun j => Sum.elim 0 (B j))
  refine ⟨D, fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (fun u => T (.inl u))
  obtain ⟨w,hw⟩ := hB (fun u => T (.inr u))
  refine ⟨Sum.elim z w, fun u y => ?_⟩
  cases u with
  | inl u => simpa [D, action, Fintype.sum_sum_type] using hz u y
  | inr u => simpa [D, action, Fintype.sum_sum_type] using hw u y

theorem Rect.add (h : Rect V m q) (k : Rect V m' q') : Rect V (m+m') (q+q') :=
  (Covers.add h k).rect (by simp) (by simp)

theorem Rect.empty (V : Slice O I) (m : ℕ) : Rect V m 0 :=
  ⟨0,fun _ => ⟨0,fun u => Fin.elim0 u⟩⟩

theorem Rect.scale (h : Rect V m q) (a : ℕ) : Rect V (a*m) (a*q) := by
  induction a with
  | zero => simpa using Rect.empty V 0
  | succ a ih => rw [Nat.succ_mul, Nat.succ_mul]; exact ih.add h

theorem Rect.pad (h : Rect V m q) (hm : m ≤ m') : Rect V m' q := by
  simpa only [Nat.add_sub_of_le hm, add_zero] using h.add (Rect.empty V (m'-m))

/-- Composing two surjections uses only the outer labels. -/
theorem Covers.compose [Fintype Q] (h : Covers V J Q) (k : Covers W Q Q') :
    Covers (joined V W) J Q' := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  let D (j : J) (u : Q') (x : I × I') := ∑ t, A j t x.1 * B t u x.2
  refine ⟨D,fun T => ?_⟩
  choose b hb using fun y => hB (fun u y' => T u (y,y'))
  choose z hz using fun o' => hA (fun t y => b y t o')
  refine ⟨fun j o => z o.2 j o.1, ?_⟩
  rintro u ⟨y,y'⟩
  rw [← hb y u y']
  have formula (j : J) (x : I) (a : I') :
      D j u (x,a) * (∑ o, joined V W o (x,a) (y,y') * z o.2 j o.1) =
      ∑ t, ∑ p, B t u a * (W p a y' * (A j t x * ∑ o, V o x y * z p j o)) := by
    unfold D
    rw [sum_mul]
    simp only [joined, Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  conv_lhs =>
    rw [action]
    arg 2; ext j
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    arg 2; ext a
    rw [formula]
  simp only [action, ← hz, mul_sum]
  -- Put both sides in the same summation order.
  conv_lhs =>
    arg 2; ext j
    arg 2; ext x
    rw [sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]

theorem Rect.compose (h : Rect V m q) (k : Rect W q q') :
    Rect (joined V W) m q' := Covers.compose h k

def prepend (I : Type) (n : ℕ) : I × (Fin n → I) ≃ (Fin (n+1) → I) :=
  Fin.consEquiv (fun _ => I)

theorem Rect.step (h : Rect V m q) (k : Rect (words V n) q q') :
    Rect (words V (n+1)) m q' := by
  apply Covers.relabel (h.compose k) (prepend O n) (prepend I n)
  intro b x y
  simp only [words, joined, prepend, Fin.consEquiv_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

theorem Rect.zeroPower (V : Slice O I) (m : ℕ) : Rect (words V 0) m m := by
  classical
  refine ⟨fun j u _ => if j = u then 1 else 0, fun T =>
    ⟨fun j _ => T j (fun i => Fin.elim0 i), fun u y => ?_⟩⟩
  simp [action, words, Subsingleton.elim y (fun i => Fin.elim0 i)]

end IntegralSlices
