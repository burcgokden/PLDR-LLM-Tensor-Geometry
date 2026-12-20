module

public import SliceCore.Carry

/-! Closure rules for a row carried across a tensor factor. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Finset
variable {I O J Q K P U J' I' O' : Type}
  [Fintype I] [Fintype O] [Fintype J] [Fintype K] [Fintype P] [Fintype J']
  [Fintype I'] [Fintype O'] {V : Slice O I} {W : Slice P K} {X : Slice O' I'}
  {m k q n : ℕ}

theorem Active.add (h : Active V W J Q) (k : Covers V J' U) :
    Active V W (J ⊕ J') (Q ⊕ U) := by
  obtain ⟨A,D,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  let L : J ⊕ J' → Q ⊕ U → I → ℤ :=
    Sum.elim (fun j => Sum.elim (A j) 0) (fun j => Sum.elim 0 (B j))
  refine ⟨L,fun x => Sum.elim (D x) 0, fun T f => ?_⟩
  obtain ⟨z,hz,hf⟩ := hA (fun p u => T p (.inl u)) f
  choose w hw using fun p => hB (fun u => T p (.inr u))
  refine ⟨fun p => Sum.elim (z p) (w p),?_,?_⟩
  · rintro p (q|u) y
    · simpa [L,action,Fintype.sum_sum_type] using hz p q y
    · simpa [L,action,Fintype.sum_sum_type] using hw p u y
  · simpa [bonus,action,Fintype.sum_sum_type] using hf

theorem Active.fin [Fintype Q] (h : Active V W J Q)
    (hj : Fintype.card J = m) (hq : Fintype.card Q = q) : Active V W (Fin m) (Fin q) := by
  let a : Fin m ≃ J := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hj])
  let b : Fin q ≃ Q := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hq])
  obtain ⟨A,D,hA⟩ := h
  refine ⟨fun j u => A (a j) (b u),fun x j => D x (a j),fun T f => ?_⟩
  obtain ⟨z,hz,hf⟩ := hA (fun p u => T p (b.symm u)) f
  refine ⟨fun p j => z p (a j),?_,?_⟩
  · intro p u y
    have e := hz p (b u) y
    rw [Equiv.symm_apply_apply] at e
    rw [← e]
    exact Equiv.sum_comp a (fun j => ∑ x, A j (b u) x * ∑ o, V o x y * z p j o)
  · intro y v
    rw [← hf]
    exact sum_congr rfl fun x _ => sum_congr rfl fun p _ =>
      congrArg (· * W p x v) (Equiv.sum_comp a
        (fun j => ∑ i, D x j () i * ∑ o, V o i y * z p j o))

theorem Active.relabel (h : Active V W J Q) (eo : O ≃ O') (ei : I ≃ I')
    (he : ∀ b x y, X (eo b) (ei x) (ei y) = V b x y) : Active X W J Q := by
  obtain ⟨A,D,hA⟩ := h
  refine ⟨fun j u x => A j u (ei.symm x),fun x j u i => D x j u (ei.symm i),fun T f => ?_⟩
  obtain ⟨z,hz,hf⟩ := hA (fun p u i => T p u (ei i)) (fun i => f (ei i))
  have e (F : J → I → ℤ) (p : P) (y : I) :
      (∑ j, ∑ i, F j (ei.symm i) * ∑ o, X o i (ei y) * z p j (eo.symm o)) =
       ∑ j, ∑ i, F j i * ∑ o, V o i y * z p j o := by
    apply sum_congr rfl
    intro j _
    apply (Fintype.sum_equiv ei _ _ ?_).symm
    intro i
    simp only [Equiv.symm_apply_apply]
    congr 1
    apply Fintype.sum_equiv eo
    intro b
    rw [he,Equiv.symm_apply_apply]
  refine ⟨fun p j b => z p j (eo.symm b),?_,?_⟩
  · intro p u y
    obtain ⟨i,rfl⟩ := ei.surjective y
    exact (e (fun j => A j u) p i).trans (hz p u i)
  · intro y v
    obtain ⟨i,rfl⟩ := ei.surjective y
    rw [← hf]
    exact sum_congr rfl fun x _ => sum_congr rfl fun p _ =>
      congrArg (· * W p x v) (e (fun j => D x j ()) p i)

def flipPrepend (I : Type) (n : ℕ) : (Fin n → I) × I ≃ (Fin (n+1) → I) :=
  (Equiv.prodComm _ _).trans (prepend I n)

omit [Fintype I] [Fintype O] in
theorem flip_word (V : Slice O I) (n : ℕ) (b : (Fin n → O) × O)
    (x y : (Fin n → I) × I) :
    words V (n+1) (flipPrepend O n b) (flipPrepend I n x) (flipPrepend I n y) =
      joined (words V n) V b x y := by
  simp only [words, joined,flipPrepend,Equiv.trans_apply,Equiv.prodComm_apply,prepend,
    Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  exact mul_comm _ _

theorem carry_step (h : Active (words V n) V (Fin m) (Fin k))
    (l : Active V V (Fin k) (Fin q)) :
    Active (words V (n+1)) V (Fin m) (Fin (q+1)) :=
  ((h.next l).fin (by simp) (by simp)).relabel _ _ (flip_word V n)

theorem carry_close (h : Active (words V n) V (Fin m) (Fin k)) (l : Rect V k q) :
    Rect (words V (n+1)) m (q+1) :=
  ((h.close l).rect (by simp) (by simp)).relabel _ _ (flip_word V n)

theorem carry_start (h : Active V V (Fin m) (Fin k)) :
    Active (words V 1) V (Fin m) (Fin k) := by
  let e (T : Type) : T ≃ (Fin 1 → T) := (Equiv.funUnique (Fin 1) T).symm
  apply h.relabel (e _) (e _)
  intro b x y
  simp [words,e]

end IntegralSlices
