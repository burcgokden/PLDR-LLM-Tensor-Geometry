module
public import Proofs.IntegerRates
public import Proofs.Triangular

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

open IntegralSlices
variable [Fintype I] [Fintype L] [Fintype J]

def fromRows (M : Matrix (I × I) L ℝ) : Tensor ℝ I I L :=
  fun a => Matrix.of fun l b => M (a,b) l

omit [Fintype J] in
lemma conversion_entry (M : Matrix (I × I) L ℝ) (P Q : Matrix I I ℝ)
    (R : Matrix J L ℝ) (x y : I) (z : J) :
    (kronecker Pᵀ Qᵀ * M * Rᵀ) (x,y) z =
      (R * (∑ a, P a x • fromRows M a) * Q) z y := by
  rw [Matrix.mul_assoc R]
  simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,kronecker,
    kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fromRows,
    of_apply,sum_mul,mul_sum]
  apply sum_congr rfl
  intro l _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
lemma recovery_flat (M : Matrix (I × I) L ℝ) (G : Matrix (I × I) J ℝ) (m : ℕ) :
    recovers (fromRows M) (fromRows G) m ↔
    ∃ (P : Fin m → Matrix I I ℝ) (Q : Matrix I I ℝ) (R : Fin m → Matrix L J ℝ),
      ∑ t, kronecker (P t) Q * M * R t = G := by
  constructor
  · rintro ⟨P,Q,R,h⟩
    refine ⟨fun t => (P t)ᵀ,Qᵀ,fun t => (R t)ᵀ,?_⟩
    ext ⟨x,y⟩ z
    simp only [Matrix.sum_apply,conversion_entry]
    rw [← Matrix.sum_apply,h];rfl
  · rintro ⟨P,Q,R,h⟩
    refine ⟨fun t => (P t)ᵀ,Qᵀ,fun t => (R t)ᵀ,?_⟩
    intro x
    ext z y
    rw [Matrix.sum_apply]
    simp_rw [← conversion_entry,transpose_transpose]
    rw [← Matrix.sum_apply,h];rfl

def realForm (X : Matrix (I × I) L ℚ) : Tensor ℝ I I L := fromRows (X.map (Rat.castHom ℝ))

omit [Fintype I] [Fintype L] in
lemma from_tokens (M : Matrix (I × I) L ℝ) (T : Type) [DecidableEq T] :
    tokens (fromRows M) T = fromRows (token T M) := by
  funext x;ext z y
  by_cases e : x.1=y.1 <;> simp [tokens,token,fromRows,e]

lemma from_outer (I : Type) [DecidableEq I] :
    outer (K:=ℝ) I = fromRows (1 : Matrix (I × I) (I × I) ℝ) := by
  funext x;ext z y
  by_cases e : z=(x,y) <;> simp [fromRows,outer,Matrix.one_apply,eq_comm,e]

omit [Fintype I] [Fintype L] in
lemma from_power (M : Matrix (I × I) L ℚ) (n : ℕ) :
    power (realForm M) n = fromRows ((powerMat M n).map (Rat.castHom ℝ)) := by
  funext x;ext
  simp [power,realForm,fromRows,powerMat]

open PLGAInterpolation

lemma same_problem {d : ℕ} (X : Matrix (Cell d) (Cell d) ℚ) (n m : ℕ) :
    BilinearRates.feasible (realForm X) Unit n m ↔
    PLGAInterpolation.feasible ℝ (Fin n → Unit) X n m := by
  rw [BilinearRates.feasible,from_power,from_outer,from_tokens,from_tokens,recovery_flat]
  rfl

end BilinearRates
