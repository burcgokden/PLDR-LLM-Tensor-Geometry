module
public import Proofs.Optimal

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}
open Real IntegralSlices
open scoped Classical
variable {d : ℕ} {c : Bool}

variable (P : Price (1/2) (1/2) (1/2))

lemma from_feature (d : ℕ) (c : Bool) : P.H (table d c) ≤ P.H (feature d c) := by
  obtain ⟨W,M,h⟩ := base_extract d c
  refine le_trans (le_of_eq ?_) (P.local_maps (feature d c) (W.map (Int.castRingHom ℝ))
    (W.map (Int.castRingHom ℝ)) (M.map (Int.castRingHom ℝ)))
  congr 1
  funext i j b
  have he := congrArg (fun X : Matrix (Cell d) (Slot d c) ℚ => (Rat.castHom ℝ) (X (i,j) b)) h
  simpa [table,feature,asRat,block,flat,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker,apply_ite] using he

lemma to_feature (d : ℕ) (c : Bool) : P.H (feature d c) ≤ 2*log (width d) := by
  let U : Tri Unit Unit Unit := fun _ _ _ => 1
  let M : Tri (Index d) (Index d) (Cell d) :=
    fun i j k => if i=k.1 ∧ j=k.2 then 1 else 0
  have hu : P.H U = 0 := by rw [P.diagonal U (by simp [U])]; simp
  have hh := P.attach U ⟨(),(),(),one_ne_zero⟩ (Index d) (Index d) Unit
  have hm : P.H M ≤ 2*log (width d) := by
    have hr := P.select (wires U (Index d) (Index d) Unit)
      (fun i : Index d => ((),(),i)) (fun i : Index d => ((),(),i))
      (fun k : Cell d => ((),k))
    rw [hh,hu] at hr
    simp [wires,U,Index] at hr
    unfold M width
    convert hr using 1
    ring
  refine le_trans ?_ hm
  refine le_trans (le_of_eq ?_) (P.local_maps M (1 : Matrix (Index d) (Index d) ℝ) (1 : Matrix (Index d) (Index d) ℝ) ((polar d c).map (Rat.castHom ℝ)))
  congr 1
  funext i j b
  simp [feature,M,Matrix.one_apply,ite_and,ite_mul,Fintype.sum_prod_type]

lemma feature_ne (d : ℕ) (c : Bool) : ∃ i j k, feature d c i j k ≠ 0 := by
  refine ⟨0,0,(0,0),?_⟩
  have h : (1:ℚ) < (d:ℚ)+2 := by linarith [Nat.cast_nonneg (α:=ℚ) d]
  cases c <;> simp [feature,polar]
  have h' : (1:ℝ) < (d:ℝ)+2 := by exact_mod_cast h
  have hh : (1:ℝ) / (d+2:ℝ) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  rw [one_div] at hh
  linarith

lemma token_price (T : Type) [Fintype T] [Nonempty T] (d : ℕ) (c : Bool) :
    P.H (gram d c T) = P.H (feature d c) + log (Fintype.card T) := by
  let V := feature d c
  have hh := P.attach V (feature_ne d c) Unit Unit T
  norm_num at hh
  rw [← hh]
  apply le_antisymm
  · have h := P.select (wires V Unit Unit T)
      (fun i : T × Index d => (i.2,i.1,())) (fun i : T × Index d => (i.2,i.1,()))
      (fun k : Cell d => (k,(),()))
    convert h using 2
    funext i j k
    simp [wires,gram,V]
  · have h := P.select (gram d c T)
      (fun i : Index d × T × Unit => (i.2.1,i.1)) (fun i : Index d × T × Unit => (i.2.1,i.1))
      (fun k : Cell d × Unit × Unit => k.1)
    convert h using 2
    funext i j k
    simp [wires,gram,V]

end PLGAPrice
