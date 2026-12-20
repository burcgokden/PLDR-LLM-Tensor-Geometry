module

public import SliceCore.Carry

/-! A tensor product construction. A pair of intermediate labels can share
one remaining coefficient of the first map to fill the second map. -/
@[expose] public section
noncomputable section
namespace IntegralSlices
open Finset

variable {I O J Q K P U H : Type}
  [Fintype I] [Fintype O] [Fintype J] [Fintype Q] [Fintype K] [Fintype P]
  [DecidableEq I] {V : Slice O I} {W : Slice P K}

theorem split_pair (A : J → Q → I → ℤ) (G : J → Bool → I → ℤ) (R : J → I → I → ℤ)
    (D : I → H → K → ℤ) (B : Bool → H → K → ℤ)
    (hA : ∀ T : Q → I → ℤ, ∃ z, ∀ u y, action V A z u y = T u y)
    (hG : ∀ T : Bool → I → ℤ, ∀ c : ℤ, ∃ z, (∀ u y, action V A z u y = 0) ∧
      (∀ b y, action V G z b y = T b y) ∧ ∀ i y, action V R z i y = if i=y then c else 0)
    (hQ : Covers W Q U)
    (hB : ∀ T : I → H → K → ℤ, ∃ (v : I → Bool → P → ℤ) (c : P → ℤ), ∀ y u w,
      action W B (v y) u w + ∑ i, D y u i * ∑ b, W b i w * c b = T y u w) :
    Covers (joined V W) J (U ⊕ H) := by
  obtain ⟨E,hE⟩ := hQ
  let L (j : J) : U ⊕ H → I × K → ℤ :=
    Sum.elim (mix A E j) (fun u a => mix G B j u a + mix R D j u a)
  refine ⟨L,fun T => ?_⟩
  choose b hb using fun y : I => hE (fun u w => T (.inl u) (y,w))
  choose z hz using fun p : P => hA (fun u y => b y u p)
  let Z (j : J) (o : O × P) := z o.2 j o.1
  obtain ⟨v,c,hv⟩ := hB (fun y u w => T (.inr u) (y,w) -
    action (joined V W) L Z (.inr u) (y,w))
  choose t ht hg hr using fun p : P => hG (fun a y => v y a p) (c p)
  let X (j : J) (o : O × P) := t o.2 j o.1
  refine ⟨fun j o => Z j o + X j o,fun u x => ?_⟩
  rw [show action (joined V W) L (fun j o => Z j o + X j o) u x =
      action (joined V W) L Z u x + action (joined V W) L X u x by
    simp only [action,mul_add,sum_add_distrib]]
  rcases x with ⟨y,w⟩
  cases u with
  | inl u =>
    have e : action (joined V W) L Z (.inl u) (y,w) = T (.inl u) (y,w) :=
      (relay V W A E z b hz u y w).trans (hb y u w)
    have e' : action (joined V W) L X (.inl u) (y,w) = 0 :=
      (relay V W A E t (fun _ _ _ => 0) ht u y w).trans (by simp [action])
    rw [e,e',add_zero]
  | inr u =>
    have e : action (joined V W) L X (.inr u) (y,w) =
        action (joined V W) (mix G B) X u (y,w) +
        action (joined V W) (mix R D) X u (y,w) := by
      simp only [L, action, Sum.elim_inr, add_mul, sum_add_distrib]
    have e' : action (joined V W) (mix R D) X u (y,w) =
        ∑ i, D y u i * ∑ p, W p i w * c p := by
      refine (relay V W R D t (fun a i p => if i=a then c p else 0) hr u y w).trans ?_
      unfold action
      rw [sum_eq_single y]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have e'' : action (joined V W) (mix G B) X u (y,w) = action W B (v y) u w :=
      relay V W G B t v hg u y w
    rw [e,e',e'',hv,add_sub_cancel]

end IntegralSlices
