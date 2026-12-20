module
public import Proofs.Parametrize

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

open MvPolynomial
variable {m : ℕ}

omit [Fintype J] in
lemma avoid_polys [Infinite K] (p : A → MvPolynomial J K) (hp : ∀ i, p i ≠ 0) :
    ∃ x : J → K, ∀ i, eval x (p i) ≠ 0 := by
  by_contra! h
  apply (prod_ne_zero_iff.mpr (fun i _ => hp i) : (∏ i, p i) ≠ 0)
  apply MvPolynomial.funext
  intro x
  obtain ⟨i,hi⟩ := h x
  rw [map_prod,map_zero]
  exact prod_eq_zero (mem_univ i) hi

abbrev Charts (I L : Type) [Fintype I] [Fintype L] (m : ℕ) :=
  Σ r : Fin (Fintype.card I+1), Σ b : Fin (Fintype.card L+1),
    {_z : (Fin b.val ↪ L) × (Fin b.val ↪ I × I) // 2*Fintype.card I*r.val < m*b.val}

theorem infinite_split [Infinite K] (F : Tensor K I I L) (hm : 2*(Fintype.card I:ℝ)+1 ≤ m * gamma F) :
    splits F m := by
  choose p hp hv using fun w : Charts I L m =>
    chart_polynomial F w.1.val m w.2.2.val.1 w.2.2.val.2 w.2.2.property
  obtain ⟨x,hx⟩ := avoid_polys p hp
  let a := Function.curry x
  refine detects_split (a:=a) fun Z h => ?_
  by_contra hn
  obtain ⟨i,j,he⟩ := pivot (probe F Z) rfl
  have hb := rank_budget F hm Z
  have hr := rank_pos Z hn
  rw [add_mul,one_mul] at hb
  let w : Charts I L m :=
    ⟨⟨Z.rank,Nat.lt_succ_of_le (rank_le_card_width _)⟩,
      ⟨(probe F Z).rank,Nat.lt_succ_of_le (rank_le_card_height _)⟩,
      ⟨(i,j),by dsimp;omega⟩⟩
  exact hx w (hv w Z rfl he a h)

theorem field_split (F : Tensor K I I L) (hm : 2*(Fintype.card I:ℝ)+1 ≤ m * gamma F) :
    splits F m := by
  cases finite_or_infinite K with
  | inl h =>
    let := Fintype.ofFinite K
    exact finite_split F hm
  | inr h => exact infinite_split F hm

end BilinearRates
