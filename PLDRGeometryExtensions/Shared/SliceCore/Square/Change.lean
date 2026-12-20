module
public import SliceCore.Square.FinitePairs

/-! Extension of scalars for the column test, its kernel and the
joint images of a tuple of box slices. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Change
open Finset Module Submodule RestrictedImage Joint Rectangular Bounds
variable {K L I J : Type} [Field K] [Field L] [Algebra K L]
variable (L)

def up (x : I → K) (i : I) : L := algebraMap K L (x i)

variable [Fintype I] [DecidableEq I]
def lift (f : (I → K) →ₗ[K] (J → K)) : (I → L) →ₗ[L] (J → L) where
  toFun x := ∑ i, x i • up L (f (Pi.single i 1))
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' t x := by simp [smul_sum,mul_smul]

omit [Fintype I] in
@[simp] theorem up_single (i : I) : up L (Pi.single i (1:K)) = Pi.single i 1 := by
  funext j
  simp [up,Pi.single_apply]

theorem lift_up (f : (I → K) →ₗ[K] (J → K)) (x : I → K) :
    lift L f (up L x) = up L (f x) := by
  have e : ∑ i, x i • (Pi.single i (1:K) : I → K) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← e,map_sum]
  funext j
  simp [lift,up,Finset.sum_apply]
  simp only [Algebra.smul_def]

theorem all_up {W : Type} [AddCommGroup W] [Module L W]
    (f g : (I → L) →ₗ[L] W) (h : ∀ x : I → K, f (up L x) = g (up L x)) :
    f = g := by
  apply LinearMap.ext
  intro x
  have e : ∑ i, x i • (Pi.single i (1:L) : I → L) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul,show f (Pi.single i 1) = g (Pi.single i 1) by
    simpa using h (Pi.single i 1)]

variable [Fintype J] [DecidableEq J]
theorem lift_injective {f : (I → K) →ₗ[K] (J → K)} (hf : Function.Injective f) :
    Function.Injective (lift L f) := by
  obtain ⟨g,h⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  have he : (lift L g).comp (lift L f) = LinearMap.id := by
    apply all_up (K:=K)
    intro x
    rw [LinearMap.comp_apply,lift_up,lift_up,show g (f x) = x from LinearMap.congr_fun h x]
    rfl
  exact Function.LeftInverse.injective (g:=lift L g) fun x => LinearMap.congr_fun he x

omit [Fintype I] [DecidableEq I] in
def enlarged (S : Submodule K (I → K)) : Submodule L (I → L) :=
  span L (up L '' (S:Set (I → K)))

omit [Fintype I] [DecidableEq I] in
theorem enlarge_mono {S T : Submodule K (I → K)} (h : S ≤ T) :
    enlarged L S ≤ enlarged L T := span_mono (Set.image_mono h)

omit [Fintype I] [DecidableEq I] in
theorem up_mem {S : Submodule K (I → K)} {a : I → K} (h : a ∈ S) :
    up L a ∈ enlarged L S := subset_span ⟨a,h,rfl⟩

omit [Fintype J] [DecidableEq J] in
theorem lifted_range (f : (I → K) →ₗ[K] (J → K)) :
    LinearMap.range (lift L f) = enlarged L (LinearMap.range f) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (up_mem L ⟨_,rfl⟩)
  apply span_le.mpr
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨up L x,lift_up L f x⟩

def coords (S : Submodule K (I → K)) :=
  LinearEquiv.ofFinrankEq (R:=K) (Fin (finrank K S) → K) S (by simp)

def basisMap (S : Submodule K (I → K)) : (Fin (finrank K S) → K) →ₗ[K] I → K :=
  S.subtype.comp (coords S).toLinearMap

omit [DecidableEq I] in
theorem basis_range (S : Submodule K (I → K)) :
    LinearMap.range (basisMap S) = S := by
  rw [basisMap,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,range_subtype]

theorem basis_inj (S : Submodule K (I → K)) :
    Function.Injective (lift L (basisMap S)) :=
  lift_injective L (S.subtype_injective.comp (coords S).injective)

theorem enlarged_dim (S : Submodule K (I → K)) :
    finrank L (enlarged L S) = finrank K S := by
  have h := lifted_range L (basisMap S)
  rw [basis_range] at h
  rw [← h,LinearMap.finrank_range_of_inj (basis_inj L S)]
  simp

theorem lifted_kernel (f : (I → K) →ₗ[K] (J → K)) :
    LinearMap.ker (lift L f) = enlarged L (LinearMap.ker f) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change (lift L f) (up L x) = 0
    rw [lift_up,LinearMap.mem_ker.mp hx]
    funext i
    simp [up]
  have e := (lift L f).finrank_range_add_finrank_ker
  rw [lifted_range,enlarged_dim,Module.finrank_pi] at e
  have b := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at b
  rw [enlarged_dim]
  omega

variable {d n q : ℕ} (c : Bool) (Z : Test K d n q)

def flat : (Box d c n → K) →ₗ[K] (Word d n × Fin q → K) where
  toFun x := Function.uncurry (push c Z x)
  map_add' x y := by ext; simp [Function.uncurry]
  map_smul' a x := by ext; simp [Function.uncurry]

theorem ker_flat : LinearMap.ker (flat c Z) = Kernel c Z := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker,Kernel,LinearMap.mem_ker]
  exact ⟨fun h => funext fun i => funext fun j => congrFun h (i,j),
    fun h => funext fun ⟨i,j⟩ => congrFun (congrFun h i) j⟩

theorem expand_up (a : Coeff K d n c) (x y : Word d n) :
    expand d c n (up L a) x y = algebraMap K L (expand d c n a x y) := by
  simp [expand,up]

theorem flat_up : lift L (flat c Z) = flat c (lift L Z) := by
  apply all_up (K:=K)
  intro a
  rw [lift_up]
  funext ⟨x,j⟩
  change algebraMap K L (Z (fun i => expand d c n a i x) j) =
    lift L Z (fun i => expand d c n (up L a) i x) j
  simp_rw [expand_up]
  exact (congrFun (lift_up L Z (fun i => expand d c n a i x)) j).symm

theorem kernel_up : Kernel c (lift L Z) = enlarged L (Kernel c Z) := by
  rw [← ker_flat,← flat_up,lifted_kernel,ker_flat]

abbrev elem (a : Kernel c Z) : Kernel c (lift L Z) :=
  ⟨up L a.val,by rw [kernel_up]; exact up_mem L a.property⟩

theorem action_up (a : Kernel c Z) :
    Joint.action c (lift L Z) (elem L c Z a) = lift L (Joint.action c Z a) := by
  apply all_up (K:=K)
  intro x
  rw [lift_up,eval_action,eval_action]
  funext i
  change (∑ y, expand d c n (up L a.val) i y * up L x y) = algebraMap K L _
  simp only [expand_up,up,map_sum,map_mul]

theorem transfer_rank (a : Kernel c Z) :
    finrank L (LinearMap.range (Joint.action c (lift L Z) (elem L c Z a))) =
      finrank K (LinearMap.range (Joint.action c Z a)) := by
  rw [action_up,lifted_range,enlarged_dim]

theorem coord_range :
    LinearMap.range (lift L (basisMap (Kernel c Z))) = Kernel c (lift L Z) := by
  rw [lifted_range,basis_range,kernel_up]

def extendCoords :
    (Fin (finrank K (Kernel c Z)) → L) →ₗ[L] Kernel c (lift L Z) :=
  (lift L (basisMap (Kernel c Z))).codRestrict _ fun x => by
    rw [← coord_range]
    exact ⟨x,rfl⟩

theorem extend_surjective : Function.Surjective (extendCoords L c Z) := by
  intro y
  obtain ⟨x,h⟩ := (show y.val ∈ LinearMap.range (lift L (basisMap (Kernel c Z))) by
    rw [coord_range];exact y.property)
  exact ⟨x,Subtype.ext h⟩

theorem extend_up (x : Fin (finrank K (Kernel c Z)) → K) :
    extendCoords L c Z (up L x) = elem L c Z (coords (Kernel c Z) x) :=
  Subtype.ext (lift_up L (basisMap (Kernel c Z)) x)


end IntegralSlices.Change
