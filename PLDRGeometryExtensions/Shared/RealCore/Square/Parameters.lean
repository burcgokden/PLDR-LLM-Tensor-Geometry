module
public import SliceCore.Square.LowRank
public import SliceCore.Square.JointKernel
public import RealCore.Square.Arithmetic

/-! Field parameters for the positive-kernel strata in Appendix C.
We choose a tuple of maximum joint rank with rational free coordinates
in its kernel chart. Only the other entries need to be recorded. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.RealBounds
open Finset Module Submodule RestrictedImage Joint CeilingProof CeilingProof.Square
variable {K I O L : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype L] [DecidableEq L]

/-- Choose coordinate vectors forming a basis modulo U. The remaining
coordinates of an element of U can be assigned arbitrarily. -/
theorem free_coords (U : Submodule K (I → K)) :
    ∃ J : Finset I, J.card = finrank K ((I → K) ⧸ U) ∧
      ∀ f : I → K, ∃ v ∈ U, ∀ i ∉ J, v i = f i := by
  classical
  let v (i : I) := U.mkQ (Pi.single i 1)
  have hv : span K (Set.range v) = ⊤ := by
    rw [← U.range_mkQ]
    apply le_antisymm
    · exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
    rintro _ ⟨x,rfl⟩
    rw [← (Pi.basisFun K I).sum_repr x,map_sum]
    exact Submodule.sum_mem _ (fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (subset_span ⟨i,by simp [v]⟩))
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' K v
  let : Fintype κ := Fintype.ofInjective a ha
  let b := Basis.mk hi (le_of_eq (hs.trans hv).symm)
  refine ⟨univ.image a,?_,fun f => ?_⟩
  · rw [card_image_of_injective _ ha,card_univ,Module.finrank_eq_card_basis b]
  let u := ∑ j, b.repr (U.mkQ f) j • (Pi.single (a j) (1:K) : I → K)
  have h : U.mkQ u = U.mkQ f := by
    unfold u
    rw [map_sum]
    simp only [map_smul]
    simpa [b,v] using b.sum_repr (U.mkQ f)
  refine ⟨f-u,?_,fun i ei => ?_⟩
  · rw [← U.ker_mkQ,LinearMap.mem_ker,map_sub,h,sub_self]
  have he : u i = 0 := by
    simp only [u,Finset.sum_apply]
    apply sum_eq_zero
    intro j _
    have ne : i ≠ a j := fun e => ei (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    simp [ne]
  simp [he]

def extend (K : Type) [Field K] (J : Finset I) : (J → K) →ₗ[K] (I → K) where
  toFun v i := if h : i ∈ J then v ⟨i,h⟩ else 0
  map_add' := by intro a b; funext x; by_cases h : x ∈ J <;> simp [h]
  map_smul' := by intro t a; funext x; by_cases h : x ∈ J <;> simp [h]

omit [Fintype I] in
theorem decompose {U : Submodule K (I → K)} {J : Finset I}
    (h : ∀ f : I → K, ∃ v ∈ U, ∀ i ∉ J, v i = f i) (f : I → K) :
    ∃ v ∈ U, ∃ t : J → K, f = v + extend K J t := by
  obtain ⟨v,hv,e⟩ := h f
  refine ⟨v,hv,fun i => f i.val - v i.val,?_⟩
  funext i
  by_cases hi : i ∈ J
  · simp [extend,hi]
  simp [extend,hi,e i hi]

variable [CharZero K]

section Rational
variable {D V W : Type} [AddCommGroup D] [Module K D] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem perturb (F : D →ₗ[K] V →ₗ[K] W) (a b : D) (x : K) :
    ∃ q : ℚ, finrank K (LinearMap.range (F a)) ≤
      finrank K (LinearMap.range (F (a + ((q:K)-x) • b))) := by
  obtain ⟨s,hs,he⟩ := pencil_rank (F a) (F b)
  let g (q : ℚ) := (q:K) - x
  have hg : Function.Injective g := fun u v e => Rat.cast_injective (sub_left_inj.mp e)
  obtain ⟨t,⟨q,rfl⟩,h⟩ := ((Set.infinite_range_of_injective hg).sdiff
    ((hs.image fun t => -(t⁻¹)).insert 0)).nonempty
  have ne : g q ≠ 0 := fun z => h (Or.inl z)
  have hx : -(g q)⁻¹ ∉ s := fun z => h (Or.inr ⟨_,z,by simp⟩)
  refine ⟨q,?_⟩
  change _ ≤ finrank K (LinearMap.range (F (a + g q • b)))
  have h' : F (a + g q • b) = g q • (F b - (-(g q)⁻¹) • F a) := by
    rw [map_add,map_smul,neg_smul,sub_neg_eq_add,smul_add,smul_inv_smul₀ ne,add_comm]
  rw [h',LinearMap.range_smul _ _ ne]
  exact he _ hx

theorem rational_choice (U : Submodule K (I → K)) (J : Finset I)
    (free : ∀ f : I → K, ∃ v ∈ U, ∀ i ∉ J, v i = f i)
    (F : (L → U) →ₗ[K] V →ₗ[K] W) (a : L → U) :
    ∃ b : L → U, finrank K (LinearMap.range (F a)) ≤ finrank K (LinearMap.range (F b)) ∧
      ∀ j i, i ∉ J → ∃ q : ℚ, (b j).val i = (q:K) := by
  classical
  have step (s : Finset (L × I)) :
      ∃ b : L → U, finrank K (LinearMap.range (F a)) ≤ finrank K (LinearMap.range (F b)) ∧
        ∀ z ∈ s, z.2 ∉ J → ∃ q : ℚ, (b z.1).val z.2 = (q:K) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a,le_rfl,by simp⟩
    | @insert z s hz ih =>
      obtain ⟨b,hb,h⟩ := ih
      by_cases hx : z.2 ∈ J
      · exact ⟨b,hb,by simpa [hx] using h⟩
      obtain ⟨v,hv,e⟩ := free (Pi.single z.2 1)
      let r : L → U := Pi.single z.1 (⟨v,hv⟩ : U)
      obtain ⟨q,hq⟩ := perturb F b r ((b z.1).val z.2)
      refine ⟨_,hb.trans hq,?_⟩
      intro u hu he
      rcases mem_insert.mp hu with rfl | hu
      · refine ⟨q,?_⟩
        simp [r,e _ hx]
      obtain ⟨p,hp⟩ := h u hu he
      refine ⟨p,?_⟩
      have hh : (r u.1).val u.2 = 0 := by
        by_cases hy : u.1 = z.1
        · have hne : u.2 ≠ z.2 := fun h => hz (Prod.ext hy h ▸ hu)
          simp [r,hy,e _ he,hne]
        simp [r,hy]
      simp [hh,hp]
  obtain ⟨b,hb,h⟩ := step univ
  exact ⟨b,hb,fun j i => h (j,i) (mem_univ _)⟩

end Rational

/- Restricting the test to a coordinate complement of the joint image
does not change its rank. -/
omit [CharZero K] [Fintype I] [Fintype O] [DecidableEq O] in
theorem range_restrict {U : Submodule K (I → K)} {J : Finset I}
    (h : ∀ f : I → K, ∃ v ∈ U, ∀ i ∉ J, v i = f i) (Z : (I → K) →ₗ[K] (O → K))
    (hz : U ≤ LinearMap.ker Z) :
    LinearMap.range (Z.comp (extend K J)) = LinearMap.range Z := by
  apply le_antisymm (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨f,rfl⟩
  obtain ⟨v,hv,t,rfl⟩ := decompose h f
  have e : Z v = 0 := hz hv
  exact ⟨t,by rw [map_add,e,zero_add]; rfl⟩

def descend (Z : (I → K) →ₗ[K] (O → K)) (E : IntermediateField ℚ K) (p : K →ₗ[E] E) :
    (I → K) →ₗ[K] (O → K) where
  toFun v j := ∑ i, v i * (p (Z (Pi.single i 1) j) : K)
  map_add' := by intro a b; funext j; simp [add_mul,sum_add_distrib]
  map_smul' := by intro t a; funext j; simp [mul_sum,mul_assoc]

omit [Fintype O] [DecidableEq O] in
theorem descent_on (Z : (I → K) →ₗ[K] (O → K)) (E : IntermediateField ℚ K) (p : K →ₗ[E] E)
    (v : I → K) (hv : ∀ i, v i ∈ E) (j : O) : descend Z E p v j = (p (Z v j) : K) := by
  have he : Z v j = ∑ i, v i * Z (Pi.single i 1) j := by
    conv_lhs => rw [← (Pi.basisFun K I).sum_repr v,map_sum,Finset.sum_apply]
    simp
  rw [he,map_sum]
  change (∑ i, v i * (p (Z (Pi.single i 1) j) : K)) = _
  push_cast
  apply sum_congr rfl
  intro i _
  let t : E := ⟨v i,hv i⟩
  exact congrArg Subtype.val (p.map_smul t (Z (Pi.single i 1) j)).symm

omit [DecidableEq O] in
theorem test_parameters (Z : (I → K) →ₗ[K] (O → K)) (U : Submodule K (I → K))
    (hz : U ≤ LinearMap.ker Z) :
    let t := finrank K (LinearMap.range Z)
    let k := finrank K ((I → K) ⧸ U)
    ∃ T : Finset K, T.card ≤ t*(Fintype.card O + (k-t)) ∧
      ∀ E : IntermediateField ℚ K, (∀ z ∈ T, z ∈ E) →
      (∀ Y : (I → K) →ₗ[K] (O → K), (∀ v ∈ U, (∀ i, v i ∈ E) → Y v = 0) → U ≤ LinearMap.ker Y) →
      ∀ v : I → K, (∀ i, v i ∈ E) → ∀ j, Z v j ∈ E := by
  classical
  intro t k
  obtain ⟨J,card,h⟩ := free_coords U
  obtain ⟨T,ht,gen⟩ := Incidence.matrix_parameters (Z.comp (extend K J))
  rw [range_restrict h Z hz,Fintype.card_coe,card] at ht
  refine ⟨T,ht,fun E he known => ?_⟩
  obtain ⟨p,hp⟩ := Records.projection E
  let Y := descend Z E p
  have hy : U ≤ LinearMap.ker Y := by
    apply known
    intro v hv kv
    have e : Z v = 0 := hz hv
    funext j
    simp [Y,descent_on Z E p v kv,e]
  have eq : Y = Z := by
    have hj (v : J → K) : Y (extend K J v) = Z (extend K J v) := by
      rw [← (Pi.basisFun K J).sum_repr v,map_sum,map_sum,map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul,map_smul,map_smul]
      congr 1
      funext j
      have ee : ∀ k, (Pi.basisFun K J i) k ∈ E := by
        intro k
        by_cases ek : k=i <;> simp [ek]
      have hv : ∀ k, extend K J (Pi.basisFun K J i) k ∈ E := by
        intro k
        by_cases e : k ∈ J
        · simpa [extend,e] using ee ⟨k,e⟩
        simp [extend,e]
      exact (descent_on Z E p _ hv j).trans (hp _ (gen E he _ ee j))
    apply LinearMap.ext
    intro v
    obtain ⟨u,hu,t,rfl⟩ := decompose h v
    rw [map_add,map_add,hj,show Y u = 0 from hy hu,show Z u = 0 from hz hu]
  intro v hv j
  rw [← eq]
  exact (descent_on Z E p v hv j).symm ▸ (p (Z v j)).property

variable {d n q : ℕ} (c : Bool) (Z : (Word d n → K) →ₗ[K] (Fin q → K))

omit [DecidableEq L] in
theorem field_of_tuple (a : L → Kernel c Z) (E : IntermediateField ℚ K)
    (h : ∀ j x y, expand d c n (a j).val x y ∈ E)
    (Y : (Word d n → K) →ₗ[K] (Fin q → K))
    (hy : ∀ v ∈ spanAt c Z a univ, (∀ i, v i ∈ E) → Y v = 0) :
    spanAt c Z a univ ≤ LinearMap.ker Y := by
  apply Finset.sup_le
  rintro j _ _ ⟨v,rfl⟩
  have e : Joint.action c Z (a j) v = ∑ y, v y • (fun x => expand d c n (a j).val x y) := by
    funext x
    simp [eval_action,Finset.sum_apply,mul_comm]
  rw [e]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  apply hy
  · exact (Finset.le_sup (f:=fun i => LinearMap.range (Joint.action c Z (a i))) (mem_univ j))
      (Records.column (expand d c n (a j).val) y)
  exact fun i => h j i y

omit [DecidableEq L] in
theorem describe_tuple (a : L → Kernel c Z)
    (S : Finset K) (gen : ∀ E : IntermediateField ℚ K, (∀ z ∈ S, z ∈ E) →
      ∀ j x y, expand d c n (a j).val x y ∈ E) :
    let t := finrank K (LinearMap.range Z)
    let k := finrank K ((Word d n → K) ⧸ spanAt c Z a univ)
    ∃ T : Finset K, T.card ≤ S.card + t*(q + (k-t)) ∧
      ∀ E : IntermediateField ℚ K, (∀ z ∈ T, z ∈ E) →
      ∀ v : Word d n → K, (∀ i, v i ∈ E) → ∀ j, Z v j ∈ E := by
  classical
  intro t k
  obtain ⟨T,ht,ht'⟩ := test_parameters Z (spanAt c Z a univ)
    (Finset.sup_le fun i _ => into_ker c Z _)
  rw [Fintype.card_fin] at ht
  refine ⟨S ∪ T,(card_union_le S T).trans (Nat.add_le_add_left ht _),fun E h => ?_⟩
  exact ht' E (fun z hz => h _ (mem_union_right _ hz)) (field_of_tuple c Z a E
    (gen E fun z hz => h _ (mem_union_left _ hz)))

abbrev measured (d n : ℕ) (c : Bool) := count d c ^ n

def cost (d n : ℕ) (c : Bool) (v h : ℕ) :=
  min (Records.length d n v) (measured d n c - h)

omit [DecidableEq L] in
theorem record_tuple (hd : 1 ≤ d) (a : L → Kernel c Z) (v : ℕ)
    (hv : ∀ f : Kernel c Z, finrank K (LinearMap.range (Joint.action c Z f)) ≤ v) :
    ∃ S : Finset K, S.card ≤ Fintype.card L * Records.length d n v ∧
      ∀ E : IntermediateField ℚ K, (∀ z ∈ S, z ∈ E) →
        ∀ j x y, expand d c n (a j).val x y ∈ E := by
  classical
  choose T ht h using fun j => Records.parameters hd (expanded (a j).val) (v:=v) (hv _)
  refine ⟨univ.biUnion T,?_,fun E e j => h j E fun z hz =>
    e z (mem_biUnion.mpr ⟨j,mem_univ _,hz⟩)⟩
  exact card_biUnion_le.trans (by simpa using sum_le_sum (s:=univ) fun j _ => ht j)

theorem rational_tuple (a : L → Kernel c Z) :
    ∃ (b : L → Kernel c Z) (S : Finset K), dimAt c Z a univ ≤ dimAt c Z b univ ∧
      S.card ≤ Fintype.card L * (measured d n c - finrank K (Kernel c Z)) ∧
      ∀ E : IntermediateField ℚ K, (∀ z ∈ S, z ∈ E) →
        ∀ j x y, expand d c n (b j).val x y ∈ E := by
  classical
  let U := Kernel c Z
  obtain ⟨J,card,h⟩ := free_coords U
  obtain ⟨b,hb,rat⟩ := rational_choice U J h (concat (J:=L) (Joint.action c Z) univ) a
  rw [concat_range,concat_range] at hb
  let f (z : L × J) := (b z.1).val z.2.val
  refine ⟨b,univ.image f,hb,?_,fun E he j x y => ?_⟩
  · have hu : J.card + finrank K U = measured d n c := by
      rw [card,Submodule.finrank_quotient_add_finrank,Module.finrank_pi]
      simp only [Box,Fintype.card_fun,slots,Fintype.card_fin,count,measured]
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_coe]
    exact Nat.mul_le_mul_left _ (show J.card ≤ measured d n c - finrank K U by omega)
  change ∑ t, (words (block d c) n t x y : K) * (b j).val t ∈ E
  apply E.sum_mem
  intro t _
  apply E.mul_mem (E.intCast_mem _)
  by_cases ht : t ∈ J
  · exact he _ (mem_image.mpr ⟨(j,⟨t,ht⟩),mem_univ _,rfl⟩)
  obtain ⟨u,hu⟩ := rat j t ht
  rw [hu]
  simp

theorem description (hd : 1 ≤ d) (a : L → Kernel c Z) (v : ℕ)
    (hv : ∀ f : Kernel c Z, finrank K (LinearMap.range (Joint.action c Z f)) ≤ v) :
    let t := finrank K (LinearMap.range Z)
    let k := finrank K ((Word d n → K) ⧸ spanAt c Z a univ)
    ∃ T : Finset K, T.card ≤ Fintype.card L * cost d n c v (finrank K (Kernel c Z)) +
        t*(q + (k-t)) ∧
      ∀ E : IntermediateField ℚ K, (∀ z ∈ T, z ∈ E) →
      ∀ u : Word d n → K, (∀ i, u i ∈ E) → ∀ j, Z u j ∈ E := by
  intro t k
  unfold cost
  rcases le_total (Records.length d n v) (measured d n c - finrank K (Kernel c Z)) with p|p
  · rw [min_eq_left p]
    obtain ⟨S,hs,gen⟩ := record_tuple c Z hd a v hv
    obtain ⟨T,ht,e⟩ := describe_tuple c Z a S gen
    exact ⟨T,ht.trans (Nat.add_le_add_right hs _),e⟩
  rw [min_eq_right p]
  obtain ⟨b,S,hb,hs,gen⟩ := rational_tuple c Z a
  obtain ⟨T,ht,e⟩ := describe_tuple c Z b S gen
  have ku : finrank K ((Word d n → K) ⧸ spanAt c Z b univ) ≤ k := by
    have ha := (spanAt c Z a univ).finrank_quotient_add_finrank
    have hb' := (spanAt c Z b univ).finrank_quotient_add_finrank
    unfold dimAt at hb
    unfold k
    omega
  exact ⟨T,ht.trans (Nat.add_le_add hs (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.sub_le_sub_right ku _) _))),e⟩


end IntegralSlices.RealBounds
