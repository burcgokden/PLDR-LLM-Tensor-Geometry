module
public import Proofs.RateLower

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

variable [Fintype I] [Fintype L] [Fintype T] {m : ℕ}
section
variable [CommRing K]

def system (F : Tensor K I I L) (a : Fin m → I × I → K) :
    Matrix (I × I) (Fin m × L) K :=
  Matrix.of fun p q => ∑ i, a q.1 (i,p.2) * F i q.2 p.1

def splits (F : Tensor K I I L) (m : ℕ) :=
  ∃ (a : Fin m → I × I → K) (Y : Matrix (Fin m × L) (I × I) K),
    system F a * Y = 1

lemma splits_recover {F : Tensor K I I L} (h : splits F m) (T : Type) [Fintype T] :
    recovers (tokens F T) (tokens (outer I) T) m := by
  obtain ⟨a,Y,e⟩ := h
  let P (t : Fin m) : Matrix (T × I) (T × I) K :=
    Matrix.of fun u v => if u.1=v.1 then a t (u.2,v.2) else 0
  let R (t : Fin m) : Matrix (I × I) L K :=
    Matrix.of fun z l => Y (t,l) (z.2,z.1)
  refine ⟨P,1,R,?_⟩
  rintro ⟨u,i⟩
  ext ⟨x,y⟩ ⟨v,j⟩
  have hxy := congrArg (fun M : Matrix (I × I) (I × I) K => M (j,i) (y,x)) e
  simp only [Matrix.mul_apply,system,of_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Prod.mk.injEq] at hxy
  simp only [Matrix.mul_one,Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
    Fintype.sum_prod_type,P,R,tokens,outer,of_apply,Prod.mk.injEq,ite_mul,zero_mul,
    sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
  by_cases h : u=v
  · subst v
    simp only [ite_true]
    convert hxy using 1
    · refine sum_congr rfl fun t _ => sum_congr rfl fun l _ => mul_comm _ _
    · simp [and_comm,eq_comm]
  · simp [h]

omit [Fintype L] in
lemma system_pair (F : Tensor K I I L) (a : Fin m → I × I → K) (X : Matrix I I K)
    (t : Fin m) (l : L) :
    ((system F a)ᵀ *ᵥ (fun p => X p.1 p.2)) (t,l) = (probe F X *ᵥ a t) l := by
  simp only [mulVec,dotProduct,transpose_apply,system,of_apply,probe,Matrix.mul_apply,
    Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
end

variable [Field K]

def detects (F : Tensor K I I L) (a : Fin m → I × I → K) : Prop :=
  ∀ X : Matrix I I K, (∀ t, probe F X *ᵥ a t = 0) → X = 0

lemma detects_split {F : Tensor K I I L} {a : Fin m → I × I → K} (h : detects F a) :
    splits F m := by
  let M := system F a
  have he : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change Mᵀ *ᵥ v = 0 at hv
    let X : Matrix I I K := Matrix.of fun i j => v (i,j)
    have hz := h X (by
      intro t;funext l
      rw [← system_pair]
      exact congrFun hv (t,l))
    change v = 0
    funext p
    exact congrArg (fun W => W p.1 p.2) hz
  have hr := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [he,finrank_bot,add_zero,finrank_pi,finrank_range_mulVecLin,rank_transpose] at hr
  exact ⟨a,Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)⟩

end BilinearRates
