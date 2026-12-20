module
public import Proofs.FiniteRates

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

variable {b : ℕ} [Fintype J] {R : Type} [CommRing R]

abbrev Free (j : Fin b ↪ J) := {x : J // x ∉ Set.range j}

def blank (j : Fin b ↪ J) (u : Free j → R) (x : J) : R :=
  if h : x ∈ Set.range j then 0 else u ⟨x,h⟩

def solve (M : Matrix L J R) (i : Fin b ↪ L) (j : Fin b ↪ J)
    (u : Free j → R) (x : J) : R :=
  let P := M.submatrix i j
  if h : x ∈ Set.range j then
    -(P.adjugate *ᵥ ((M.submatrix i id) *ᵥ blank j u)) (Classical.choose h)
  else P.det * u ⟨x,h⟩

lemma solve_spec (M : Matrix L J R) (i : Fin b ↪ L) (j : Fin b ↪ J)
    (a : J → R) (ha : M *ᵥ a = 0) :
    solve M i j (fun x => a x.val) = (M.submatrix i j).det • a := by
  let P := M.submatrix i j
  let v := blank j (fun x => a x.val)
  have hv : P *ᵥ (a ∘ j) = (M.submatrix i id) *ᵥ (a-v) := by
    funext k
    refine Fintype.sum_of_injective j j.injective _ _ ?_ ?_
    · intro x hx;simp [v,blank,hx]
    · intro x;simp [P,v,blank]
  rw [mulVec_sub,show (M.submatrix i id) *ᵥ a = 0 from funext fun k => congrFun ha (i k),
    zero_sub] at hv
  have hh := congrArg (fun x => P.adjugate *ᵥ x) hv
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_neg] at hh
  funext x
  unfold solve
  dsimp only
  split
  next h =>
    have hk : j (Classical.choose h) = x := Classical.choose_spec h
    have he := congrFun hh (Classical.choose h)
    simp only [Pi.smul_apply,Pi.neg_apply,Function.comp_apply,hk] at he
    exact he.symm
  next => rfl

lemma solve_map [CommRing K] (f : R →+* K) (M : Matrix L J R) (i : Fin b ↪ L)
    (j : Fin b ↪ J) (u : Free j → R) :
    f ∘ solve M i j u = solve (M.map f) i j (f ∘ u) := by
  have hb : f ∘ blank j u = blank j (f ∘ u) := by
    funext x
    unfold blank; simp only [Function.comp_apply]
    split <;> simp
  have hv : f ∘ ((M.submatrix i id) *ᵥ blank j u) =
      ((M.map f).submatrix i id) *ᵥ blank j (f ∘ u) := by
    funext k;rw [Function.comp_apply,RingHom.map_mulVec,hb];rfl
  funext x
  simp only [Function.comp_apply,solve]
  split
  · rw [map_neg,RingHom.map_mulVec,hv,← RingHom.mapMatrix_apply,RingHom.map_adjugate];rfl
  · rw [map_mul,RingHom.map_det];rfl

lemma solve_surj [Field K] (M : Matrix L J K) (i : Fin b ↪ L) (j : Fin b ↪ J)
    (hp : IsUnit (M.submatrix i j)) (a : J → K) (ha : M *ᵥ a = 0) :
    ∃ u, solve M i j u = a := by
  let t := (M.submatrix i j).det
  have ht : t ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hp)
  refine ⟨fun x => (t⁻¹ • a) x.val,?_⟩
  rw [solve_spec M i j (t⁻¹ • a) (by rw [Matrix.mulVec_smul,ha,smul_zero])]
  exact smul_inv_smul₀ ht a

open MvPolynomial

lemma fewer_parameters [Field K] [Fintype I] (g : I → MvPolynomial J K)
    (lt : Fintype.card J < Fintype.card I) :
    ∃ p : MvPolynomial I K, p ≠ 0 ∧ ∀ z : J → K, eval (fun i => eval z (g i)) p = 0 := by
  have hh : ¬Function.Injective (aeval g : MvPolynomial I K →ₐ[K] MvPolynomial J K) := by
    intro h
    have he := (algebraicIndependent_iff_injective_aeval.mpr h).lift_cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at he
    exact lt.not_ge (by simpa using he)
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨x,y,e,n⟩ := hh
  refine ⟨x-y,sub_ne_zero.mpr n,fun z => ?_⟩
  rw [← aeval_eq_eval]
  have eq : aeval (fun i => eval z (g i)) = (aeval z).comp (aeval g) := by
    rw [MvPolynomial.comp_aeval]
    simp only [aeval_eq_eval]
  rw [eq,AlgHom.comp_apply,map_sub,e,sub_self,map_zero]

end BilinearRates
