module

public import Proofs.Anchor

/-! The quotient of the symmetric matrices by the constant direction. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible
open Matrix Wires
variable {I : Type} [Fintype I] [DecidableEq I]

def space (I : Type) [Fintype I] : Submodule ℝ (Mat I) where
  carrier := {L | Lᵀ = L ∧ average I * L * average I = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨a,b⟩ ⟨c,d⟩
    simp [transpose_add,a,c,Matrix.mul_add,Matrix.add_mul,b,d]
  smul_mem' := by
    rintro t M ⟨a,b⟩
    simp [transpose_smul,a,Matrix.mul_smul,Matrix.smul_mul,b]

def symPart (M : Mat I) : Mat I := (2:ℝ)⁻¹ • (M + Mᵀ)

def project (M : Mat I) : Mat I :=
  symPart M - average I * symPart M * average I

omit [DecidableEq I] [Fintype I] in
theorem symmetric (M : Mat I) : (symPart M)ᵀ = symPart M := by
  simp [symPart,transpose_smul,transpose_add,add_comm]

omit [DecidableEq I] [Fintype I] in
theorem fixed (M : Mat I) (h : Mᵀ = M) : symPart M = M := by
  rw [symPart,h,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

omit [DecidableEq I] in
theorem idempotent [Nonempty I] : average I * average I = average I := by
  ext i j
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp [Matrix.mul_apply,average]

omit [DecidableEq I] in
theorem subtract [Nonempty I] (M : Mat I) (hs : Mᵀ = M) :
    M - average I * M * average I ∈ space I := by
  let E := average I
  have he : Eᵀ = E := rfl
  have hp : E * E = E := idempotent
  change (M-E*M*E)ᵀ = M-E*M*E ∧ E*(M-E*M*E)*E = 0
  constructor
  · rw [transpose_sub,transpose_mul,transpose_mul,he,hs,Matrix.mul_assoc]
  · rw [mul_sub,sub_mul,← Matrix.mul_assoc E (E * M), ← Matrix.mul_assoc E E,
      hp, Matrix.mul_assoc (E * M) E E, hp, sub_self]

omit [DecidableEq I] in
theorem scalar [Nonempty I] (M : Mat I) :
    ∃ t : ℝ, average I * M * average I = t • average I := by
  refine ⟨(∑ j, ∑ k, (1 / (Fintype.card I : ℝ)) * M k j),?_⟩
  ext i j
  simp only [Matrix.mul_apply,average,of_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]

omit [DecidableEq I] in
theorem dimension [Nonempty I] :
    Module.finrank ℝ (space I) = (Fintype.card I + 1).choose 2 - 1 := by
  let E := average I
  have he : Eᵀ = E := rfl
  have hp : E * E = E := idempotent
  let read : (space I × ℝ) → (Sym2 I → ℝ) := fun x =>
    Sym2.lift ⟨fun i j => (x.1.val + x.2 • E) i j,fun i j => by
      have h : (x.1.val+x.2 • E)ᵀ = x.1.val+x.2 • E := by
        rw [transpose_add,transpose_smul,he,x.1.property.1]
      exact congrArg (fun M => M j i) h⟩
  let L : (space I × ℝ) →ₗ[ℝ] (Sym2 I → ℝ) :=
    { toFun := read
      map_add' := by
        intro x y; funext p
        induction p using Sym2.inductionOn with
        | _ i j => simp [read,add_mul]; ring
      map_smul' := by
        intro t x; funext p
        induction p using Sym2.inductionOn with
        | _ i j => simp [read]; ring }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨X,t⟩ hx
    have h : X.val+t • E = 0 := by
      ext i j
      exact congrFun hx s(i,j)
    have ht : t • E = 0 := by
      have e := congrArg (fun M => E*M*E) h
      change E*(X.val+t • E)*E = E*0*E at e
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hp,hp,
        show E*X.val*E = 0 from X.property.2,zero_add,Matrix.mul_zero,Matrix.zero_mul] at e
      exact e
    rw [ht,add_zero] at h
    have hn : E ≠ 0 := by
      let i := Classical.arbitrary I
      intro h0
      have hf : (Fintype.card I : ℝ) ≠ 0 := by positivity
      simpa [E,average,hf] using congrArg (fun M => M i i) h0
    exact Prod.ext (Subtype.ext h) ((smul_eq_zero.mp ht).resolve_right hn)
  have surj : Function.Surjective L := by
    intro z
    let M : Mat I := Matrix.of fun i j => z s(i,j)
    have hs : Mᵀ = M := by ext i j; simp [M,Sym2.eq_swap]
    obtain ⟨t,ht⟩ := scalar M
    refine ⟨(⟨_,subtract M hs⟩,t),?_⟩
    funext p
    induction p using Sym2.inductionOn with
    | _ i j =>
      change (M-average I*M*average I+t • average I) i j = M i j
      rw [ht,sub_add_cancel]
  have h := (LinearEquiv.ofBijective L ⟨inj,surj⟩).finrank_eq
  rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Sym2.card] at h
  omega

theorem recover_project (M : Mat I) :
    recover (average I) (symPart M * (1-average I)) = project M :=
  recover_identity _ _ (symmetric _) rfl

theorem project_mul [Nonempty I] (M : Mat I) :
    project M * (1-average I) = symPart M * (1-average I) := by
  let E := average I
  have h : E*(1-E) = 0 := by rw [mul_sub, Matrix.mul_one,show E*E=E from idempotent,sub_self]
  rw [project, sub_mul, Matrix.mul_assoc (average I * symPart M) (average I), h,
    Matrix.mul_zero,sub_zero]

end PLDR.Visible
