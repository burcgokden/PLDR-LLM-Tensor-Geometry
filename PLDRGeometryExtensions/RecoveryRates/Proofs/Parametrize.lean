module
public import Proofs.Chart

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

open MvPolynomial
variable {r b m : ℕ}

abbrev Param (I : Type) (m r : ℕ) (j : Fin b ↪ (I × I)) :=
  (I × Fin r) ⊕ (Fin r × I) ⊕ (Fin m × Free j)

lemma param_size (j : Fin b ↪ (I × I)) (h : 2*Fintype.card I*r < m*b) :
    Fintype.card (Param I m r j) < Fintype.card (Fin m × I × I) := by
  have hr : Fintype.card (Free j) = Fintype.card (I × I) - b := by
    rw [show Fintype.card (Free j) = _ from Fintype.card_subtype_compl
      (p:=fun x => x ∈ Set.range j),Fintype.card_congr (Equiv.ofInjective j j.injective).symm,
      Fintype.card_fin]
  have hb := Fintype.card_le_of_injective _ j.injective
  rw [Fintype.card_fin] at hb
  unfold Param
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_prod,Fintype.card_prod,hr]
  simp only [Fintype.card_fin]
  nlinarith [congrArg (fun x => m*x) (Nat.sub_add_cancel hb)]

omit [Fintype L] in
lemma map_probe {R : Type} [CommRing R] (f : R →+* K) (F : Tensor R I I L)
    (Z : Matrix I I R) :
    (probe F Z).map f = probe (changeRing f F) (Z.map f) := by
  ext i j
  simp [probe,changeRing,Matrix.mul_apply]

omit [Fintype L] in
lemma chart_polynomial (F : Tensor K I I L) (r m : ℕ) (i : Fin b ↪ L)
    (j : Fin b ↪ (I × I)) (h : 2*Fintype.card I*r < m*b) :
    ∃ p : MvPolynomial (Fin m × I × I) K, p ≠ 0 ∧
      ∀ (Z : Matrix I I K), Z.rank = r → IsUnit ((probe F Z).submatrix i j) →
      ∀ a : Fin m → I × I → K, (∀ t, probe F Z *ᵥ a t = 0) →
        eval (Function.uncurry a) p = 0 := by
  let R := MvPolynomial (Param I m r j) K
  let U : Matrix I (Fin r) R := Matrix.of fun x y => X (Sum.inl (x,y))
  let V : Matrix (Fin r) I R := Matrix.of fun x y => X (Sum.inr (Sum.inl (x,y)))
  let W (t : Fin m) : Free j → R := fun y => X (Sum.inr (Sum.inr (t,y)))
  let M := probe (changeRing MvPolynomial.C F) (U * V)
  let g : Fin m × I × I → R := fun z => solve M i j (W z.1) z.2
  obtain ⟨p,hp,hg⟩ := fewer_parameters g (param_size j h)
  refine ⟨p,hp,?_⟩
  intro Z hz hu a ha
  obtain ⟨P,Q,e⟩ := factor Z hz
  choose u he using fun t => solve_surj _ _ _ hu _ (ha t)
  let z : Param I m r j → K := Sum.elim (fun x => P x.1 x.2)
    (Sum.elim (fun y => Q y.1 y.2) (fun y => u y.1 y.2))
  let f : R →+* K := eval z
  have hU : U.map f = P := by ext x y;exact MvPolynomial.eval_X (f:=z) (.inl (x,y))
  have hV : V.map f = Q := by ext x y;exact MvPolynomial.eval_X (f:=z) (.inr (.inl (x,y)))
  have hW (t) : f ∘ W t = u t := by funext x;exact MvPolynomial.eval_X (f:=z) (.inr (.inr (t,x)))
  have hF : changeRing f (changeRing MvPolynomial.C F) = F := by
    funext a;ext x y;exact MvPolynomial.eval_C (f:=z) _
  have hM : M.map f = probe F Z := by
    unfold M
    rw [map_probe,hF,Matrix.map_mul,hU,hV,← e]
  have e' : (fun k => eval z (g k)) = Function.uncurry a := by
    funext k
    have H := solve_map f M i j (W k.1)
    rw [hW,hM,he] at H
    exact congrFun H k.2
  rw [← e']
  exact hg z

end BilinearRates
