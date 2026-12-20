module
public import SliceCore.Windows

/-! Linear algebra for the joint-image argument in Appendix C.
The final lemma provides simultaneous maximizers over infinite fields. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Joint
open Module Submodule Finset
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- At a maximum-rank member of a pencil, every infinitesimal
variation maps the kernel into the image. No derivative or choice
of minors is needed. The field can have positive characteristic. -/
theorem tangent [Infinite K] (A B : V →ₗ[K] W)
    (h : ∀ t : K, finrank K (LinearMap.range (B - t • A)) ≤ finrank K (LinearMap.range A))
    (x : V) (hx : A x = 0) : B x ∈ LinearMap.range A := by
  classical
  by_contra out
  let S := LinearMap.range A
  let R := S × K
  let add : R →ₗ[K] W := S.subtype.comp (LinearMap.fst K S K) +
    (LinearMap.snd K S K).smulRight (B x)
  have inj : LinearMap.ker add = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨y,c⟩ he
    change y.val + c • B x = 0 at he
    have hc : c = 0 := by
      by_contra ne
      have hz : c • B x ∈ S := by rw [eq_neg_of_add_eq_zero_right he]; exact S.neg_mem y.property
      exact out (by simpa only [inv_smul_smul₀ ne] using S.smul_mem c⁻¹ hz)
    subst c
    simp only [zero_smul,add_zero] at he
    exact Prod.ext (Subtype.ext he) rfl
  obtain ⟨f,hf⟩ := add.exists_leftInverse_of_injective inj
  have fid (y : S) (c : K) : f (y.val + c • B x) = (y,c) := LinearMap.congr_fun hf (y,c)
  obtain ⟨u,hu⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have up (y : S) : A (u y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hu y)
  let T : Module.End K R := (f.comp B).comp (u.comp (LinearMap.fst K S K))
  obtain ⟨t,ht⟩ := T.finite_hasEigenvalue.exists_notMem
  let lift : R →ₗ[K] V := u.comp (LinearMap.fst K S K) -
    t • (LinearMap.snd K S K).smulRight x
  let g := (B - t • A).rangeRestrict.comp lift
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨y,c⟩ e
    have he := congrArg Subtype.val e
    change B (u y - t • c • x) - t • A (u y - t • c • x) = 0 at he
    simp only [map_sub,map_smul,hx,smul_zero,sub_zero,up] at he
    have eq : B (u y) = t • (y.val + c • B x) := by
      rw [smul_add,add_comm]
      exact sub_eq_zero.mp (by rw [← sub_sub,he])
    by_contra hn
    apply ht
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=(y,c))
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
    change f (B (u y)) = t • (y,c)
    rw [eq,map_smul,fid]
  have hd : finrank K R ≤ finrank K (LinearMap.range (B - t • A)) :=
    LinearMap.finrank_le_finrank_of_injective hg
  have hr : finrank K R = finrank K (LinearMap.range A) + 1 := by
    simp [R,S,Module.finrank_prod]
  exact (Nat.not_succ_le_self _) (hr ▸ (hd.trans (h t)))

/-- Adding a block after any subset gains at least as much rank as
adding it after all the other blocks. -/
theorem increment {I : Type} [Fintype I] [DecidableEq I]
    (U : I → Submodule K W) (z : ℕ)
    (hz : ∀ i, finrank K (((univ.erase i).sup U) : Submodule K W) + z ≤ finrank K ((univ.sup U) : Submodule K W))
    (i : I) (s : Finset I) (hi : i ∉ s) :
    finrank K ((s.sup U) : Submodule K W) + z ≤ finrank K (((insert i s).sup U) : Submodule K W) := by
  have h : s.sup U ≤ (univ.erase i).sup U :=
    Finset.sup_le fun a ha => Finset.le_sup (mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩)
  have he : U i ⊔ (univ.erase i).sup U = univ.sup U := by
    rw [← Finset.sup_insert,insert_erase (mem_univ i)]
  have hi' := Submodule.finrank_mono (inf_le_inf_left (U i) h)
  have a := Submodule.finrank_sup_add_finrank_inf_eq (U i) (s.sup U)
  have b := Submodule.finrank_sup_add_finrank_inf_eq (U i) ((univ.erase i).sup U)
  rw [he] at b
  rw [Finset.sup_insert]
  have := hz i
  omega

theorem joint_dimensions {I : Type} [Fintype I] [DecidableEq I]
    (U : I → Submodule K W) (z : ℕ)
    (hz : ∀ i, finrank K (((univ.erase i).sup U) : Submodule K W) + z ≤ finrank K ((univ.sup U) : Submodule K W)) :
    Fintype.card I * z ≤ finrank K ((univ.sup U) : Submodule K W) ∧
    ∀ i, finrank K (U i) + (Fintype.card I-1)*z ≤ finrank K ((univ.sup U) : Submodule K W) := by
  have aux (s t : Finset I) (h : Disjoint s t) :
      finrank K ((s.sup U) : Submodule K W) + t.card*z ≤ finrank K (((s ∪ t).sup U) : Submodule K W) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.union_empty]; simp
    | @insert i t hi ih =>
      rw [disjoint_insert_right] at h
      have hin : i ∉ s ∪ t := by simp [hi,h.1]
      rw [card_insert_of_notMem hi,add_mul,one_mul,← add_assoc,union_insert]
      exact (Nat.add_le_add_right (ih h.2) z).trans (increment U z hz i _ hin)
  constructor
  · have a := aux ∅ univ (by simp)
    rw [Finset.empty_union,Finset.sup_empty,finrank_bot,zero_add,card_univ] at a
    exact a
  intro i
  have e : {i} ∪ univ.erase i = univ := by simp
  have a := aux {i} (univ.erase i) (by simp)
  rw [e,sup_singleton,card_erase_of_mem (mem_univ i),card_univ] at a
  exact a

set_option maxHeartbeats 900000 in
/-- Take U to be the joint image of all the other blocks. The
subspace X where A lands in U has codimension equal to the last
rank increment. Every alternative block B sends X into the joint
image when the initial concatenation has maximum rank. -/
theorem joint_tangent [Infinite K] [FiniteDimensional K V]
    (A B : V →ₗ[K] W) (U : Submodule K W)
    (h : ∀ t : K, finrank K (LinearMap.range (B - t • A) ⊔ U : Submodule K W) ≤
      finrank K (LinearMap.range A ⊔ U : Submodule K W)) :
    let X := U.comap A
    let S := LinearMap.range A ⊔ U
    finrank K (V ⧸ X) + finrank K U = finrank K S ∧ X ≤ S.comap B := by
  intro X S
  let D := A.coprod U.subtype
  let F := B.comp (LinearMap.fst K V U)
  have ran : LinearMap.range D = S := by
    unfold D S
    rw [LinearMap.range_coprod,Submodule.range_subtype]
  let e : X ≃ₗ[K] LinearMap.ker D :=
    { toFun := fun x => ⟨(x.val,-(⟨A x.val,x.property⟩ : U)),by
        rw [LinearMap.mem_ker]
        change A x.val + -(A x.val) = 0
        exact add_neg_cancel _⟩
      invFun := fun y => ⟨y.val.1,by
        have z : A y.val.1 + y.val.2.val = 0 := y.property
        change A y.val.1 ∈ U
        rw [eq_neg_of_add_eq_zero_left z]
        exact U.neg_mem y.val.2.property⟩
      left_inv := by intro x; rfl
      right_inv := by
        intro y
        have z : A y.val.1 + y.val.2.val = 0 := y.property
        exact Subtype.ext (Prod.ext rfl (Subtype.ext (eq_neg_of_add_eq_zero_right z).symm))
      map_add' := by
        intro x y
        apply Subtype.ext
        exact Prod.ext rfl (Subtype.ext (by
          change -A (x.val + y.val) = -A x.val + -A y.val
          rw [map_add]; abel))
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact Prod.ext rfl (Subtype.ext (by simp)) }
  constructor
  · have rank := D.finrank_range_add_finrank_ker
    rw [ran,← e.finrank_eq,Module.finrank_prod] at rank
    have codim := X.finrank_quotient_add_finrank
    omega
  have hmax (t : K) :
      finrank K (LinearMap.range (F - t • D)) ≤ finrank K (LinearMap.range D) := by
    rw [ran]
    apply le_trans _ (h t)
    apply Submodule.finrank_mono
    rintro y ⟨⟨v,u⟩,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨(B - t • A) v,⟨v,rfl⟩, -(t • u.val), U.neg_mem (U.smul_mem _ u.property),?_⟩
    change B v - t • A v + -(t • u.val) = B v - t • (A v + u.val)
    rw [smul_add]
    abel
  intro v hv
  let k := e ⟨v,hv⟩
  have ht := tangent D F hmax k.val k.property
  rw [ran] at ht
  exact ht

/-- Along a pencil, a finite spectrum contains every exceptional scalar.
Project back to the old range to reduce to a square endomorphism. -/
theorem pencil_rank (A B : V →ₗ[K] W) :
    ∃ s : Set K, s.Finite ∧ ∀ t ∉ s, finrank K (LinearMap.range A) ≤
      finrank K (LinearMap.range (B - t • A)) := by
  let S := LinearMap.range A
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  obtain ⟨u,hu⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let f : Module.End K S := (p.comp B).comp u
  refine ⟨_,f.finite_hasEigenvalue,fun t ht => ?_⟩
  let g := (B - t • A).rangeRestrict.comp u
  suffices Function.Injective g from LinearMap.finrank_le_finrank_of_injective this
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v e
  have he : B (u v) - t • A (u v) = 0 := congrArg Subtype.val e
  have up : A (u v) = v.val := congrArg Subtype.val (LinearMap.congr_fun hu v)
  have pp : p v.val = v := LinearMap.congr_fun hp v
  by_contra hn
  apply ht
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
  change p (B (u v)) = t • v
  rw [sub_eq_zero.mp he,up,map_smul,pp]

theorem both_ranks (A B : V →ₗ[K] W) :
    ∃ s : Set K, s.Finite ∧ ∀ t ∉ s,
        finrank K (LinearMap.range A) ≤ finrank K (LinearMap.range (B - t • A)) ∧
        finrank K (LinearMap.range B) ≤ finrank K (LinearMap.range (B - t • A)) := by
  obtain ⟨s,hs,p⟩ := pencil_rank A B
  obtain ⟨r,hr,q⟩ := pencil_rank B A
  refine ⟨_,((hs.union (hr.image fun t => t⁻¹)).insert 0),?_⟩
  intro t ht
  have hn : t ≠ 0 := fun h => ht (Or.inl h)
  have hi : t⁻¹ ∉ r := fun h => ht (Or.inr (Or.inr ⟨_,h,inv_inv t⟩))
  refine ⟨p t (fun h => ht (Or.inr (Or.inl h))),?_⟩
  have he : B - t • A = (-t) • (A - t⁻¹ • B) := by
    rw [neg_smul,smul_sub,smul_inv_smul₀ hn,neg_sub]
  rw [he,LinearMap.range_smul _ _ (neg_ne_zero.mpr hn)]
  exact q _ hi

variable {D J : Type} [AddCommGroup D] [Module K D] [Fintype J]

/-- A common parameter simultaneously attains every maximal rank
in a finite family of linear matrix systems. -/
theorem simultaneous [Infinite K] (F : J → D →ₗ[K] V →ₗ[K] W) :
    ∃ a : D, ∀ b : D, ∀ j, finrank K (LinearMap.range (F j b)) ≤
      finrank K (LinearMap.range (F j a)) := by
  classical
  let score (x : D) := ∑ j, finrank K (LinearMap.range (F j x))
  have finite : (Set.range score).Finite := by
    refine (Set.finite_Iic (Fintype.card J * finrank K W)).subset ?_
    rintro _ ⟨x,rfl⟩
    change score x ≤ _
    simpa using (sum_le_sum (s:=univ) fun j _ => (LinearMap.range (F j x)).finrank_le)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Set.exists_max_image (Set.range score) id finite ⟨_,0,rfl⟩
  refine ⟨a,fun b => ?_⟩
  choose s hs h using fun j => both_ranks (F j a) (F j b)
  obtain ⟨t,ht⟩ := (Set.finite_iUnion hs).exists_notMem
  have key (j : J) := h j t (fun he => ht (Set.mem_iUnion.mpr ⟨j,he⟩))
  intro j
  by_contra! bad
  apply (not_lt_of_ge (ha (score (b - t • a)) ⟨_,rfl⟩))
  unfold id score
  apply sum_lt_sum
  · intro i _
    rw [map_sub,map_smul]
    exact (key i).1
  refine ⟨j,mem_univ j,?_⟩
  rw [map_sub,map_smul]
  exact bad.trans_le (key j).2

def concat (F : D →ₗ[K] V →ₗ[K] W) (s : Finset J) : (J → D) →ₗ[K] (J → V) →ₗ[K] W where
  toFun a := ∑ j ∈ s, (F (a j)).comp (LinearMap.proj j)
  map_add' := by intro a b; simp [LinearMap.add_comp,sum_add_distrib]
  map_smul' := by intro t a; simp [LinearMap.smul_comp,smul_sum]

omit [FiniteDimensional K W] [Fintype J] in
theorem concat_apply (F : D →ₗ[K] V →ₗ[K] W) (s : Finset J) (a : J → D) (v : J → V) :
    concat F s a v = ∑ j ∈ s, F (a j) (v j) := by
  simp [concat,LinearMap.sum_apply]

omit [FiniteDimensional K W] [Fintype J] in
theorem concat_range (F : D →ₗ[K] V →ₗ[K] W) (s : Finset J) (a : J → D) :
    LinearMap.range (concat F s a) = s.sup (fun j => LinearMap.range (F (a j))) := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [concat_apply]
    exact Submodule.sum_mem _ fun j hj => (Finset.le_sup (f:=fun i => LinearMap.range (F (a i))) hj)
      (show F (a j) (v j) ∈ LinearMap.range (F (a j)) from ⟨v j,rfl⟩)
  apply Finset.sup_le
  rintro j hj _ ⟨v,rfl⟩
  refine ⟨Pi.single j v,?_⟩
  rw [concat_apply,Finset.sum_eq_single_of_mem j hj]
  · simp
  intro i _ ne
  simp [ne]

def joint (F : D →ₗ[K] V →ₗ[K] W) (a : J → D) (s : Finset J) : Submodule K W :=
  s.sup fun j => LinearMap.range (F (a j))

/-- The same tuple maximizes the concatenation rank on every subset.
This includes individual blocks and every one-block deletion. -/
theorem maximal_tuple [Infinite K] (F : D →ₗ[K] V →ₗ[K] W) :
    ∃ a : J → D, ∀ b : J → D, ∀ s : Finset J,
      finrank K (joint F b s) ≤
      finrank K (joint F a s) := by
  classical
  obtain ⟨a,ha⟩ := simultaneous (fun s : Finset J => concat F s)
  refine ⟨a,fun b s => ?_⟩
  have h := ha b s
  rw [concat_range,concat_range] at h
  exact h

omit [Fintype J] [FiniteDimensional K W] in
theorem replace_range [DecidableEq J] (F : D →ₗ[K] V →ₗ[K] W)
    (a : J → D) (i : J) (s : Finset J) (hi : i ∈ s) (b : D) :
    joint F (Function.update a i b) s =
      LinearMap.range (F b) ⊔ joint F a (s.erase i) := by
  have h : joint F (Function.update a i b) (s.erase i) = joint F a (s.erase i) := by
    apply Finset.sup_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold joint at h ⊢
  have e := Finset.sup_insert (s:=s.erase i) (f:=fun j => LinearMap.range (F (Function.update a i b j))) (b:=i)
  rw [insert_erase hi,Function.update_self,h] at e
  exact e

omit [Fintype J] [FiniteDimensional K W] in
theorem delete_range [DecidableEq J] (F : D →ₗ[K] V →ₗ[K] W)
    (a : J → D) (i : J) (s : Finset J) (hi : i ∈ s) :
    joint F a s = LinearMap.range (F (a i)) ⊔ joint F a (s.erase i) := by
  simpa using replace_range F a i s hi (a i)


end IntegralSlices.Joint
