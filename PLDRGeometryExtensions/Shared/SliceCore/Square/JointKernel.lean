module
public import SliceCore.Square.JointImage
public import SliceCore.Square.JointCount

/-! A common maximizing tuple in the kernel of the actual column test.
The assertions use unnormalized integer increments and the normalized
dimension of the space of box coefficients. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Joint
open Finset Module Submodule RestrictedImage
variable {K : Type} [Field K] {d n q : ℕ}
  (c : Bool) (Z : (Word d n → K) →ₗ[K] (Fin q → K))

abbrev Kernel := LinearMap.ker (push c Z)

def action : Kernel c Z →ₗ[K] (Word d n → K) →ₗ[K] (Word d n → K) where
  toFun a := Matrix.toLin' (Matrix.of (expand d c n a.val))
  map_add' := by
    intro a b
    rw [← map_add]
    congr 1
    ext i j
    simp
  map_smul' := by
    intro t a
    simp only [RingHom.id_apply,← map_smul]
    congr 1
    ext i j
    simp

theorem eval_action (a : Kernel c Z) (v : Word d n → K) :
    action c Z a v = fun x => ∑ y, expand d c n a.val x y * v y := rfl

theorem into_ker (a : Kernel c Z) : LinearMap.range (action c Z a) ≤ LinearMap.ker Z := by
  rintro _ ⟨v,rfl⟩
  have e : action c Z a v = ∑ y, v y • (fun x => expand d c n a.val x y) := by
    funext x
    simp [eval_action,Finset.sum_apply,mul_comm]
  rw [e]
  apply Submodule.sum_mem
  intro y _
  exact Submodule.smul_mem _ _ (show Z (fun x => expand d c n a.val x y) = 0 from
    congrFun (show push c Z a.val = 0 from a.property) y)

def fraction := (finrank K (Kernel c Z):ℝ) / (count d c:ℝ)^n

theorem kernel_restricted (hd : 1 ≤ d) (X U : Space K d n)
    (h : ∀ a : Kernel c Z, X ≤ U.comap (action c Z a)) :
    fraction c Z ≤ portion U + beta d c n * loss X ∧
    fraction c Z ≤ psi (weight c (d+2:ℕ)) (portion U) + 2 * beta d c n * loss X := by
  let f := (expand d c n (K:=K)).domRestrict (Kernel c Z)
  have e : Function.Injective f := fun a b h => Subtype.ext (faithful d c n h)
  unfold fraction
  rw [← show finrank K (LinearMap.range f) = finrank K (Kernel c Z) from LinearMap.finrank_range_of_inj e]
  apply joint_bounds hd
  · rintro _ ⟨v,rfl⟩
    exact expanded _
  · rintro _ ⟨a,rfl⟩ v hv
    exact h a hv

variable {I : Type} [Fintype I] [DecidableEq I]
def spanAt (a : I → Kernel c Z) (s : Finset I) := joint (action c Z) a s

def dimAt (a : I → Kernel c Z) (s : Finset I) := finrank K (spanAt c Z a s)

structure Profile (a : I → Kernel c Z) (i : I) (z : ℕ) : Prop where
  maximum : ∀ b : I → Kernel c Z, ∀ s, dimAt c Z b s ≤ dimAt c Z a s
  deleted : ∀ b : I → Kernel c Z, ∀ j, dimAt c Z b (univ.erase j) ≤ dimAt c Z a (univ.erase i)
  increment : dimAt c Z a (univ.erase i) + z = dimAt c Z a univ
  first : ∀ f : Kernel c Z, finrank K (LinearMap.range (action c Z f)) +
    (Fintype.card I - 1)*z ≤ dimAt c Z a univ
  total : Fintype.card I * z ≤ dimAt c Z a univ
  contained : spanAt c Z a univ ≤ LinearMap.ker Z
  global : fraction c Z ≤ psi (weight c (d+2:ℕ)) (portion (LinearMap.ker Z))
  linear : fraction c Z ≤ portion (spanAt c Z a univ) + beta d c n * (z / ((d+2:ℕ):ℝ)^n)
  quadratic : fraction c Z ≤ psi (weight c (d+2:ℕ)) (portion (spanAt c Z a univ)) +
    2 * beta d c n * (z / ((d+2:ℕ):ℝ)^n)

set_option maxHeartbeats 900000 in
/-- All the joint-image inequalities in Appendix C hold simultaneously
for an actual kernel tuple, over any infinite field. -/
theorem profile [Infinite K] [Nonempty I] (hd : 1 ≤ d) :
    ∃ (a : I → Kernel c Z) (i : I) (z : ℕ), Profile c Z a i z := by
  let A := action c Z
  obtain ⟨a,ha⟩ := maximal_tuple (J:=I) A
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => dimAt c Z a (univ.erase j)) univ_nonempty
  let U := spanAt c Z a (univ.erase i)
  let W := spanAt c Z a univ
  let X := U.comap (A (a i))
  let z := finrank K ((Word d n → K) ⧸ X)
  have ew : W = LinearMap.range (A (a i)) ⊔ U := delete_range A a i univ (mem_univ i)
  have hm (b : Kernel c Z) (t : K) :
      finrank K (LinearMap.range (A b - t • A (a i)) ⊔ U : Space K d n) ≤
      finrank K (LinearMap.range (A (a i)) ⊔ U : Space K d n) := by
    have h := ha (Function.update a i (b-t • a i)) univ
    rw [replace_range A a i univ (mem_univ i),map_sub,map_smul] at h
    rw [← ew]
    exact h
  have hz : dimAt c Z a (univ.erase i) + z = dimAt c Z a univ := by
    change finrank K U + z = finrank K W
    rw [ew,add_comm]
    exact (joint_tangent _ _ U (hm 0)).1
  have hX (b : Kernel c Z) : X ≤ W.comap (A b) := by
    rw [ew]
    exact (joint_tangent _ _ U (hm b)).2
  have bd := kernel_restricted c Z hd X W hX
  change fraction c Z ≤ portion W + beta d c n * (z / ((d+2:ℕ):ℝ)^n) ∧
    fraction c Z ≤ psi (weight c (d+2:ℕ)) (portion W) +
      2 * beta d c n * (z / ((d+2:ℕ):ℝ)^n) at bd
  have hdim := joint_dimensions (fun j => LinearMap.range (A (a j))) z
    (fun j => (Nat.add_le_add_right (hi j (mem_univ j)) z).trans hz.le)
  refine ⟨a,i,z,ha,fun b j => (ha b (univ.erase j)).trans (hi j (mem_univ j)),hz,
    ?_,hdim.1,?_,?_,bd.1,bd.2⟩
  · intro f
    have h := ha (fun _ => f) {i}
    unfold joint at h
    rw [sup_singleton,sup_singleton] at h
    exact (Nat.add_le_add_right h _).trans (hdim.2 i)
  · exact Finset.sup_le fun j _ => into_ker c Z _
  · have hp : 0 < (count d c:ℝ) := by exact_mod_cast positive d c
    apply (div_le_iff₀ (pow_pos hp _)).mpr
    rw [mul_comm]
    exact kernel_bound hd c Z


end IntegralSlices.Joint
