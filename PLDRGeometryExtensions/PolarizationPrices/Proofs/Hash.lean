module
public import Mathlib

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

/-! Finite hashing on a tight support. We count seeds by translation along one
coordinate, so no probabilistic independence axiom is needed. -/

def induced (x : E → A) (y : E → B) (z : E → C) (s : Finset E) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ r : E, x r = x i → y r = y j → z r = z k →
    r = i ∧ r = j ∧ r = k

def adj (x : E → A) (y : E → B) (z : E → C) (i j : E) :=
  x i = x j ∨ y i = y j ∨ z i = z j

open scoped Classical

variable [Fintype E] [Fintype I] [Field K] [Fintype K]

lemma collision (f g : I → K) (h : f ≠ g) :
    (univ.filter (fun t : I → K => t ⬝ᵥ f = t ⬝ᵥ g)).card * Fintype.card K ≤
      Fintype.card (I → K) := by
  classical
  let s := univ.filter (fun t : I → K => t ⬝ᵥ f = t ⬝ᵥ g)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  let v : I → K := Pi.single a (1:K)
  let add : (↥s × K) → (I → K) := fun o => o.1.val + o.2 • v
  have ev (o : ↥s × K) : (add o ⬝ᵥ (f-g)) = o.2 * (f a-g a) := by
    have he := (mem_filter.mp o.1.property).2
    unfold add
    rw [add_dotProduct,dotProduct_sub,he,sub_self,zero_add,
      smul_dotProduct]
    simp [v,Pi.single_apply,dotProduct,ite_mul]
  have hin : Function.Injective add := by
    rintro ⟨x,r⟩ ⟨y,t⟩ he
    have h1 := congrArg (fun w => w ⬝ᵥ (f-g)) he
    rw [ev,ev] at h1
    have h2 : r=t := mul_right_cancel₀ (sub_ne_zero.mpr ha) h1
    subst t
    exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective add hin

def clean (x : E → A) (y : E → B) (z : E → C)
    (a b : E → I → K) (t : I → K) :=
  univ.filter fun i => ∀ j, adj x y z i j → t ⬝ᵥ a i = t ⬝ᵥ a j → t ⬝ᵥ b i = t ⬝ᵥ b j → i = j

lemma seeds (x : E → A) (y : E → B) (z : E → C) (a b : E → I → K)
    (hin : ∀ i j, a i = a j → b i = b j → i = j)
    (hd : ∀ i, 2 * (univ.filter (adj x y z i)).card ≤ Fintype.card K) :
    ∃ t : I → K, Fintype.card E ≤ 2*(clean x y z a b t).card := by
  classical
  let f := clean x y z a b
  have hhalf (i : E) : Fintype.card (I → K) ≤ 2*(univ.filter fun t => i ∈ f t).card := by
    let N := univ.filter (adj x y z i)
    let bad (j : E) := univ.filter (fun t : I → K =>
      i ≠ j ∧ t ⬝ᵥ a i = t ⬝ᵥ a j ∧ t ⬝ᵥ b i = t ⬝ᵥ b j)
    let U := univ.filter fun t => i ∈ f t
    have sub : Uᶜ ⊆ N.biUnion bad := by
      intro t ht
      have hn : i ∉ f t := by simpa [U] using ht
      simp only [f,clean,mem_filter,mem_univ,true_and] at hn
      push Not at hn
      obtain ⟨j,hj,ha,hb,hij⟩ := hn
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,
        mem_filter.mpr ⟨mem_univ _,hij,ha,hb⟩⟩
    have he (j : E) : (bad j).card * Fintype.card K ≤ Fintype.card (I → K) := by
      by_cases h : a i = a j
      · by_cases h' : b i = b j
        · simp [bad,hin i j h h']
        refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (collision _ _ h')
        exact fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.2.2⟩
      · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (collision _ _ h)
        exact fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.2.1⟩
    have hb : (Uᶜ).card * Fintype.card K ≤ N.card * Fintype.card (I → K) := by
      refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
      rw [sum_mul]
      simpa using sum_le_sum (s:=N) fun j _ => he j
    have hk : 2*(Uᶜ).card ≤ Fintype.card (I → K) := by
      apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=K))
      have hh : 2*N.card ≤ Fintype.card K := hd i
      nlinarith only [hb,Nat.mul_le_mul_right (Fintype.card (I→K)) hh]
    rw [card_compl] at hk
    change _ ≤ 2 * U.card
    omega
  obtain ⟨t,_,hmax⟩ := exists_max_image univ (fun t => (f t).card) univ_nonempty
  refine ⟨t,?_⟩
  have h := sum_le_sum (s:=univ) (fun i _ => hhalf i)
  have hh : (∑ i, (univ.filter (fun v => i ∈ f v)).card) = ∑ v, (f v).card := by
    have he (i : E) : (univ.filter (fun v => i ∈ f v)).card = ∑ v, if i ∈ f v then 1 else 0 := by
      simp
    simp_rw [he]
    rw [sum_comm];simp
  rw [← mul_sum,hh,sum_const,card_univ,smul_eq_mul] at h
  have h' := h.trans (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hmax))
  rw [card_univ,smul_eq_mul] at h'
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=I→K))
  unfold f at h'
  linarith

omit [Fintype E] in
lemma offsets (s : Finset E) (a b : E → K) (S : Finset K) :
    ∃ w : K × K, ∃ v : Finset E, v ⊆ s ∧
      s.card * S.card ≤ v.card * Fintype.card K ^ 2 ∧
      ∀ i ∈ v, w.1 + a i ∈ S ∧ w.1 + a i = w.2 + b i := by
  let key (e : E × K) := (e.2-a e.1,e.2-b e.1)
  let v (w : K × K) := s.filter fun i => w.1 + a i ∈ S ∧ w.1+a i = w.2+b i
  obtain ⟨w,_,hm⟩ := exists_max_image univ (fun w => (v w).card) univ_nonempty
  refine ⟨w,v w,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  rw [← card_product,pow_two,← Fintype.card_prod,← card_univ]
  apply card_le_mul_card_image_of_maps_to (f:=key) (fun _ _ => mem_univ _)
  intro u hu
  refine le_trans ?_ (hm u hu)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨e,k⟩ h
    obtain ⟨hi,hk⟩ := mem_filter.mp h
    subst u
    simp [v,key,(mem_product.mp hi).1,(mem_product.mp hi).2]
  · rintro ⟨e,k⟩ h ⟨e',k'⟩ h' he
    change e = e' at he
    subst e'
    have hx := congrArg Prod.fst ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    exact Prod.ext rfl (sub_left_inj.mp (show k - a e = k' - a e from hx))

lemma extract (x : E → A) (y : E → B) (z : E → C) (a : A → I → K) (b : B → I → K)
    (hin : ∀ i j, a (x i) = a (x j) → b (y i) = b (y j) → i = j)
    (hc : ∀ i j, z i = z j → a (x i) + b (y i) = a (x j) + b (y j))
    (hd : ∀ i, 2 * (univ.filter (adj x y z i)).card ≤ Fintype.card K)
    (S : Finset K) (hs : ThreeAPFree (S : Set K)) :
    ∃ v : Finset E, induced x y z v ∧ Fintype.card E * S.card ≤ 2*v.card * Fintype.card K ^ 2 := by
  obtain ⟨t,ht⟩ := seeds x y z (a ∘ x) (b ∘ y) hin hd
  obtain ⟨w,v,hv,he,h⟩ := offsets (clean x y z (a ∘ x) (b ∘ y) t)
    (fun i => t ⬝ᵥ a (x i)) (fun i => t ⬝ᵥ b (y i)) S
  refine ⟨v,?_,by linarith only [Nat.mul_le_mul_right S.card ht,he]⟩
  intro i hi j hj k hk r rx ry rz
  have hab := congrArg (fun f => t ⬝ᵥ f) (hc r k rz)
  simp only [rx,ry,dotProduct_add] at hab
  have eq : (w.1 + t ⬝ᵥ a (x i)) + (w.1 + t ⬝ᵥ a (x j)) =
      (w.1 + t ⬝ᵥ a (x k)) + (w.1 + t ⬝ᵥ a (x k)) := by
    rw [(h j hj).2]
    conv_rhs => rhs;rw [(h k hk).2]
    linear_combination hab
  have h1 := hs (h i hi).1 (h k hk).1 (h j hj).1 eq
  have h2 := hs (h j hj).1 (h k hk).1 (h i hi).1 ((add_comm _ _).trans eq)
  have hs1 : t ⬝ᵥ a (x i) = t ⬝ᵥ a (x k) := add_left_cancel h1
  have hs2 : t ⬝ᵥ b (y j) = t ⬝ᵥ b (y k) :=
    add_left_cancel (((h j hj).2.symm.trans h2).trans (h k hk).2)
  have same (e : E) (he : e ∈ v) (hnear : adj x y z e r)
      (h' : w.1 + t ⬝ᵥ a (x e) = w.1 + t ⬝ᵥ a (x k)) : r = e := by
    have ha : t ⬝ᵥ a (x e) = t ⬝ᵥ a (x i) := (add_left_cancel h').trans hs1.symm
    have hb : t ⬝ᵥ b (y e) = t ⬝ᵥ b (y j) :=
      (show t ⬝ᵥ b (y e) = t ⬝ᵥ b (y k) from
        add_left_cancel (((h e he).2.symm.trans h').trans (h k hk).2)).trans hs2.symm
    exact ((mem_filter.mp (hv he)).2 r hnear (by simpa [Function.comp_def,rx] using ha)
      (by simpa [Function.comp_def,ry] using hb)).symm
  exact ⟨same i hi (.inl rx.symm) h1,same j hj (.inr (.inl ry.symm)) h2,
    same k hk (.inr (.inr rz.symm)) rfl⟩

lemma large_free (n p : ℕ) [Fact p.Prime] (h : 2*n < p) :
    ∃ S : Finset (ZMod p), ThreeAPFree (S : Set (ZMod p)) ∧
      n * Real.exp (-4 * Real.sqrt (Real.log n)) ≤ (S.card:ℝ) := by
  obtain ⟨t,ht,he,hs⟩ := rothNumberNat_spec n
  have inj (i j : ℕ) (hi : i < p) (hj : j < p) (e : (i : ZMod p) = j) : i = j :=
    by
      have ht : i % p = j % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
      rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at ht
  have bnd {i : ℕ} (h : i ∈ t) : i < n := mem_range.mp (ht h)
  refine ⟨t.image (fun x : ℕ => (x:ZMod p)),?_,?_⟩
  · intro x hx y hy z hz e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have h1 := bnd hi
    have h2 := bnd hj
    have h3 := bnd hk
    have ha : i + k = j+j := inj _ _ (by omega) (by omega) (by simpa using e)
    exact congrArg Nat.cast (hs hi hj hk ha)
  · rw [card_image_of_injOn,he]
    · exact Behrend.roth_lower_bound
    · intro i hi j hj e;exact inj i j ((bnd hi).trans_le (by omega)) ((bnd hj).trans_le (by omega)) e

def degree (x : E → A) (a : A) :=
  (univ.filter (fun i => x i = a)).card

lemma degree_bound (x : E → A) (y : E → B) (z : E → C) (i : E) :
    (univ.filter (adj x y z i)).card ≤ degree x (x i) + degree y (y i) + degree z (z i) := by
  let f := univ.filter fun j => x j = x i
  let g := univ.filter fun j => y j = y i
  let h := univ.filter fun j => z j = z i
  refine le_trans (card_le_card (t:= f ∪ g ∪ h) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  intro j hj
  simp only [f,g,h,mem_union,mem_filter,mem_univ,true_and]
  rcases (mem_filter.mp hj).2 with e|e|e
  · exact .inl (.inl e.symm)
  · exact .inl (.inr e.symm)
  · exact .inr e.symm

end PLGAPrice
