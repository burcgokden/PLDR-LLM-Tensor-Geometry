module
public import SliceCore.Rectangular

/-! The incidence bound over a field of characteristic zero. A rank-t
obstruction can be described by t columns and coefficients of all other
columns. Over the field they generate, independent linear constraints
reduce the number of further parameters. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Incidence
open Module Submodule Finset Matrix RestrictedImage Rectangular
open scoped Cardinal
variable {K I J : Type} [Field K] [CharZero K] [Fintype I] [Fintype J]

theorem generators {a : I → K} (h : AlgebraicIndependent ℚ a) (s : Finset K)
    (ha : ∀ i, a i ∈ IntermediateField.adjoin ℚ (s : Set K)) :
    Fintype.card I ≤ s.card := by
  classical
  have ht : (AlgebraicIndependent.matroid ℚ K).Indep (Set.range a) := h.to_subtype_range
  let M := AlgebraicIndependent.matroid ℚ K
  have hsub : Set.range a ⊆ M.closure (s : Set K) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,hu,v,hv,e⟩ := IntermediateField.mem_adjoin_iff_div.mp (ha i)
    rw [e,div_eq_mul_inv]
    let S := Algebra.adjoin ℚ (s : Set K)
    have a : IsAlgebraic S u := isAlgebraic_algebraMap (⟨u,hu⟩ : S)
    have b : IsAlgebraic S v := isAlgebraic_algebraMap (⟨v,hv⟩ : S)
    exact a.mul b.inv
  have hc : #(Set.range a) ≤ #(s : Set K) := by
    rw [ht.cRk_eq_cardinalMk]
    exact (M.cRk_mono hsub).trans ((M.cRk_closure _).le.trans (M.cRk_le_cardinalMk _))
  have hcard := Cardinal.mk_range_eq_of_injective h.injective
  simp only [Cardinal.lift_id] at hcard
  rw [hcard] at hc
  simpa using hc

omit [CharZero K] in
theorem range_bound {E : Type} [Field E] [Algebra E K] {V : Type}
    [AddCommGroup V] [Module E V] [Module.Finite E V]
    {U : Type} [AddCommGroup U] [Module K U] [Module E U] [IsScalarTower E K U] [Module.Finite K U]
    (f : V →ₗ[E] U) :
    finrank K (span K (Set.range f)) ≤ finrank E V := by
  let b := Module.finBasis E V
  let g := fun i => f (b i)
  have le : span K (Set.range f) ≤ span K (Set.range g) := by
    apply span_le.mpr
    rintro y ⟨x,rfl⟩
    have hx : x ∈ span E (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | smul c x _ h =>
      rw [f.map_smul,← IsScalarTower.algebraMap_smul K]
      exact smul_mem _ _ h
  exact (finrank_mono le).trans (by simpa [Set.finrank] using finrank_range_le_card g (R:=K))

theorem matrix_parameters [DecidableEq I] (Z : (I → K) →ₗ[K] (J → K)) :
    let t := finrank K (LinearMap.range Z)
    ∃ S : Finset K, S.card ≤ t * (Fintype.card J + (Fintype.card I - t)) ∧
      ∀ E : IntermediateField ℚ K, (∀ x ∈ S, x ∈ E) →
      ∀ u : I → K, (∀ i, u i ∈ E) → ∀ j, Z u j ∈ E := by
  classical
  intro t
  let v (i : I) := Z.rangeRestrict (Pi.single i 1)
  have hv : span K (Set.range v) = ⊤ := by
    apply eq_top_iff.mpr
    rintro ⟨_,x,rfl⟩ _
    change Z.rangeRestrict x ∈ _
    rw [← (Pi.basisFun K I).sum_repr x, map_sum]
    exact Submodule.sum_mem _ (fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (subset_span ⟨i,by simp [v]⟩))
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' K v
  let : Fintype κ := Fintype.ofInjective a ha
  let b := Basis.mk hi (le_of_eq (hs.trans hv).symm)
  have ht : Fintype.card κ = t := (Module.finrank_eq_card_basis b).symm
  let R := {i // i ∉ Set.range a}
  let S := univ.image fun u : κ × J => (b u.1).val u.2
  let T := univ.image fun u : κ × R => b.repr (v u.2.val) u.1
  have hr : Fintype.card R = Fintype.card I - t := by
    rw [show Fintype.card R = _ from Fintype.card_subtype_compl (p:=fun i => i ∈ Set.range a)]
    rw [Fintype.card_congr (Equiv.ofInjective a ha).symm,ht]
  refine ⟨S ∪ T, ?_,fun E h => ?_⟩
  · apply (card_union_le _ _).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add (by simpa [ht] using (card_image_le (f:=fun u : κ × J =>
      (b u.1).val u.2) (s:=univ))) (by simpa [ht,hr] using
      (card_image_le (f:=fun u : κ × R => b.repr (v u.2.val) u.1) (s:=univ)))
  have hb (i : κ) (j : J) : (b i).val j ∈ E :=
    h _ (mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
  have hcol (i : I) (j : J) : (v i).val j ∈ E := by
    by_cases e : i ∈ Set.range a
    · obtain ⟨k,rfl⟩ := e
      simpa [b] using hb k j
    rw [← b.sum_repr (v i),Submodule.coe_sum,Finset.sum_apply]
    apply E.sum_mem
    intro k _
    exact E.mul_mem (h _ (mem_union_right _ (mem_image.mpr
      ⟨(k,⟨i,e⟩),mem_univ _,rfl⟩))) (hb k j)
  intro u hu j
  rw [← (Pi.basisFun K I).sum_repr u,map_sum,Finset.sum_apply]
  apply E.sum_mem
  intro i _
  rw [map_smul]
  simpa [v] using E.mul_mem (hu i) (hcol i j)

variable {d n q l : ℕ}

def contraction (E : IntermediateField ℚ K) (x : I → J → K) :
    (I → J → E) →ₗ[E] K where
  toFun y := ∑ i, ∑ j, x i j * (y i j : K)
  map_add' y z := by simp [mul_add,sum_add_distrib]
  map_smul' a y := by
    change _ = (a:K) * ∑ i, ∑ j, x i j * (y i j : K)
    simp [mul_sum,mul_left_comm]

def extend (E : IntermediateField ℚ K) (x : I → J → K) :
    LinearMap.ker (contraction E x) →ₗ[E] (I → J → K) where
  toFun y i j := (y.val i j : K)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp; rfl

theorem contain (E : IntermediateField ℚ K) (x : I → J → K)
    (T : IntermediateField ℚ K)
    (h : ∀ y : LinearMap.range (contraction E x), y.val ∈ T) (i : I) (j : J) : x i j ∈ T := by
  classical
  apply h ⟨x i j,?_⟩
  exact ⟨Pi.single i (Pi.single j 1),by simp [contraction,Pi.single_apply,ite_apply,apply_ite ((↑) : E → K),mul_ite]⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem constrained (E : IntermediateField ℚ K) (c : Bool) (Z : Test K d n q)
    (hz : ∀ u : Word d n → K, (∀ i, u i ∈ E) → ∀ j, Z u j ∈ E)
    (x : Word d n → Fin q → K)
    (h : ∀ b, ∑ i, ∑ j, x i j * push c Z b i j = 0) :
    ∃ S : Finset K, S.card + finrank K (LinearMap.range (push c Z)) ≤
        Fintype.card (Word d n) * q ∧
      ∀ T : IntermediateField ℚ K, E ≤ T → (∀ z ∈ S, z ∈ T) → ∀ i j, x i j ∈ T := by
  classical
  let f := contraction E x
  let g := extend E x
  have le : LinearMap.range (push c Z) ≤ span K (Set.range g) := by
    rintro _ ⟨b,rfl⟩
    rw [← (Pi.basisFun K (Box d c n)).sum_repr b, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    apply Submodule.smul_mem
    apply subset_span
    let y : Box d c n → K := Pi.single i 1
    have hy (u : Word d n) (j : Fin q) : push c Z y u j ∈ E := by
      apply hz
      intro a
      simp [expand,y,Pi.single_apply]
    let z := fun u j => (⟨push c Z y u j,hy u j⟩ : E)
    have he : z ∈ LinearMap.ker f := h y
    exact ⟨⟨z,he⟩,by simp [g,extend,z,y]⟩
  let B := Module.finBasis E (LinearMap.range f)
  let a := fun i => (B i).val
  refine ⟨univ.image a,?_,fun T ht hs => ?_⟩
  · have cnt : (univ.image a).card ≤ finrank E (LinearMap.range f) :=
      card_image_le.trans (by simp)
    have hb := (finrank_mono le).trans (range_bound g)
    exact (Nat.add_le_add cnt hb).trans (by simpa [f,Module.finrank_pi_fintype]
      using f.finrank_range_add_finrank_ker.le)
  exact contain E x T (by
    intro y
    rw [← B.sum_repr y,Submodule.coe_sum]
    apply T.sum_mem
    intro i _
    exact T.mul_mem (ht (B.repr y i).property) (hs _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))

def StrictRank (K : Type) [Field K] (d : ℕ) (c : Bool) (n q l : ℕ) : Prop :=
  ∀ Z : Test K d n q, Z ≠ 0 →
    let t := finrank K (LinearMap.range Z)
    t * (q + ((d+2)^n - t)) + 2 ≤ l * finrank K (LinearMap.range (push c Z))

abbrev Axis (d n q l : ℕ) := Fin l × Fin q × Word d n

def move (a : Axis d n q l → K) (b : Fin l → Fin q → Word d n → ℤ) (s : K)
    (i : Fin l) (j : Fin q) (u : Word d n) := a (i,j,u) + s * (b i j u : K)

set_option maxHeartbeats 1200000 in
/-- Every point of a generic parallel line is good. The parameter of the
line may lie in the same field as the independent entries. -/
theorem no_bad_point (c : Bool) (gap : StrictRank K d c n q l)
    {a : Axis d n q l → K} (ha : AlgebraicIndependent ℚ a)
    (b : Fin l → Fin q → Word d n → ℤ) (s : K) :
    ¬fails (push c) l (coords (move a b s)) := by
  classical
  rintro ⟨Z,hz,h⟩
  let t := finrank K (LinearMap.range Z)
  let r := finrank K (LinearMap.range (push c Z))
  have rank : t * (q + ((d+2)^n - t)) + 2 ≤ l*r := gap Z hz
  obtain ⟨S,hs,hS⟩ := matrix_parameters Z
  let E := IntermediateField.adjoin ℚ (↑(insert s S) : Set K)
  have he : ∀ x ∈ S, x ∈ E := fun _ hx =>
    IntermediateField.subset_adjoin _ _ (mem_insert_of_mem hx)
  let x := fun i u j => move a b s i j u
  have eq (i) (v : Box d c n → K) :
      ∑ u, ∑ j, x i u j * push c Z v u j = 0 := LinearMap.congr_fun (h i) v
  choose T hc hT using fun i => constrained E c Z (hS E he) (x i) (eq i)
  let U := insert s S ∪ univ.biUnion T
  let D := IntermediateField.adjoin ℚ (U : Set K)
  have hu : ∀ v ∈ U, v ∈ D := fun _ hv => IntermediateField.subset_adjoin _ _ hv
  have le : E ≤ D := IntermediateField.adjoin_le_iff.mpr
    (fun v hv => hu v (mem_union_left _ hv))
  have hv (i j u) : a (i,j,u) ∈ D := by
    have e : x i u j ∈ D := hT i D le
      (fun v h => hu v (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))) _ _
    have es : s ∈ D := hu _ (mem_union_left _ (mem_insert_self _ _))
    have := D.sub_mem e (D.mul_mem es (D.intCast_mem (b i j u)))
    simpa [x,move] using this
  have lb := generators ha U (by rintro ⟨i,j,u⟩; exact hv i j u)
  have ub := (card_union_le (insert s S) (univ.biUnion T)).trans
    (Nat.add_le_add (card_insert_le s S) (card_biUnion_le))
  have e : (∑ i, (T i).card) + l*r ≤ l*(Fintype.card (Word d n)*q) := by
    have g := sum_le_sum (s:=univ) (fun i _ => hc i)
    simpa [sum_add_distrib,r] using g
  have w : Fintype.card (Word d n) = (d+2)^n := by simp [Word,Index]
  simp only [Axis,Fintype.card_prod,Fintype.card_fin,w] at lb
  simp only [Fintype.card_fin,w] at hs
  rw [w,Nat.mul_comm ((d+2)^n) q] at e
  unfold U at lb
  change S.card ≤ t * (q + ((d+2)^n - t)) at hs
  omega

theorem onto_line (c : Bool) (gap : StrictRank K d c n q l)
    {a : Axis d n q l → K} (ha : AlgebraicIndependent ℚ a)
    (b : Fin l → Fin q → Word d n → ℤ) (s : K) :
    onto c (move a b s) := by
  intro U
  obtain ⟨v,hv⟩ := reaches (coords _) (no_bad_point c gap ha b s) U
  exact ⟨v, fun j u => by simpa [coords,Pi.single_apply,ite_apply] using hv j u⟩


end IntegralSlices.Incidence
