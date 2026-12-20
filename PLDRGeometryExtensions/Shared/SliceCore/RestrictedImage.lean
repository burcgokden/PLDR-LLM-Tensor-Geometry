module

public import SliceCore.Capacity

/-! Image-restricted slices in Appendix C. The field is arbitrary.
We order pairs by the sum of the first two letters, breaking ties
by the first letter. Earlier columns then control both image flags. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.RestrictedImage
open Finset Module

section Flag
variable {K X Y α H : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [LinearOrder H]
  (f : α → X →ₗ[K] Y) (key : α → H)

def vanish (s : Set α) : Submodule K X where
  carrier := {x | ∀ i ∈ s, f i x = 0}
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add,hx i hi,hy i hi,zero_add]
  zero_mem' := by intro i _; exact map_zero _
  smul_mem' := by
    intro r x hx i hi
    rw [map_smul,hx i hi,smul_zero]

def layer (i : α) : Submodule K Y :=
  (vanish f {j | key j < key i}).map (f i)

theorem step (s : Set α) (i : α) :
    finrank K ((vanish f s).map (f i)) + finrank K (vanish f (insert i s)) =
      finrank K (vanish f s) := by
  let L := (f i).domRestrict (vanish f s)
  have er : LinearMap.range L = (vanish f s).map (f i) := by
    ext y
    exact ⟨fun ⟨x,e⟩ => ⟨x,x.property,e⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩
  let e : LinearMap.ker L ≃ₗ[K] vanish f (insert i s) :=
    { toFun := fun x => ⟨x.val.val,by
        intro j hj
        rcases Set.mem_insert_iff.mp hj with rfl|hj
        · exact x.property
        · exact x.val.property j hj⟩
      invFun := fun x =>
        ⟨⟨x.val,fun j h => x.property j (Set.mem_insert_of_mem _ h)⟩,x.property i (Set.mem_insert _ _)⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [← er,← e.finrank_eq]
  exact L.finrank_range_add_finrank_ker

theorem split_dim [Fintype α] (hin : Function.Injective key)
    (sep : ∀ x, (∀ i, f i x = 0) → x = 0) :
    (∑ i, finrank K (layer f key i)) = finrank K X := by
  classical
  have induction_step (s : Finset α) (down : ∀ i ∈ s, ∀ j, key j < key i → j ∈ s) :
      (∑ i ∈ s, finrank K (layer f key i)) + finrank K (vanish f s) = finrank K X := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|hs
      · have e : vanish f (↑(∅ : Finset α)) = ⊤ := by ext; simp [vanish]
        rw [e]; simp
      obtain ⟨i,hi,hmax⟩ := s.exists_max_image key hs
      have eq : (↑(s.erase i) : Set α) = {j | key j < key i} := by
        ext j
        simp only [mem_coe,mem_erase,Set.mem_ofPred_eq]
        exact ⟨fun ⟨e,h⟩ => lt_of_le_of_ne (hmax j h) (fun g => e (hin g)),
          fun h => ⟨fun e => (ne_of_lt h) (congrArg key e),down i hi j h⟩⟩
      have e := step f (↑(s.erase i) : Set α) i
      rw [← coe_insert,insert_erase hi,eq] at e
      have h := ih _ (erase_ssubset hi) (by
        intro k hk j hj
        rw [← mem_coe,eq] at hk ⊢
        exact lt_trans hj hk)
      rw [eq] at h
      rw [← sum_erase_add _ _ hi,add_assoc,layer,e]
      exact h
  have zero : vanish f (↑(univ : Finset α)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact sep x fun i => hx i (mem_univ _)
  have h := induction_step univ (by simp)
  rw [zero,finrank_bot,add_zero] at h
  exact h

end Flag

def psi (t x : ℝ) := (1-t)*x+t*x^2
def weight (c : Bool) (w : ℝ) :=
  (w*(w-2*(if c then 1 else 0))) / (w*(w+1)-2*(if c then 1 else 0))

theorem weight_range {w : ℝ} (hw : 3 ≤ w) (c : Bool) :
    0 ≤ weight c w ∧ weight c w ≤ 1 := by
  cases c <;> norm_num [weight]
  all_goals
    have hp : 0 < w := by linarith
    first
    | exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩
    | have hh : 0 < w*(w+1)-2 := by nlinarith
      exact ⟨div_nonneg (by nlinarith) hh.le,(div_le_one hh).mpr (by nlinarith)⟩

theorem psi_mono {t x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) (h : x ≤ y) :
    psi t x ≤ psi t y := by
  exact add_le_add (mul_le_mul_of_nonneg_left h (by linarith))
    (mul_le_mul_of_nonneg_left (by nlinarith) ht)

theorem coupled {t x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (1-t)*(psi t x + psi t y) + 2*t*psi t (min x y) ≤
      (1-t)*(x+y)+2*t*(x*y) := by
  have step (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (h : u ≤ v) :
      (1-t)*(psi t u + psi t v) + 2*t*psi t u ≤ (1-t)*(u+v)+2*t*(u*v) := by
    have a : 0 ≤ 1-t := by linarith
    have b : 0 ≤ 1-v := by linarith
    have c : 0 ≤ v-u := by linarith
    have eq : 0 ≤ t*(v-u)*((1-t)*(1-v)+(1+t)*u) := by positivity
    unfold psi
    linarith
  rcases le_total x y with h|h
  · rw [min_eq_left h]; exact step _ _ hx hy' h
  · rw [min_eq_right h,add_comm (psi t x),add_comm x y,mul_comm x y]
    exact step _ _ hy hx' h

section Estimate
variable {I : Type} [Fintype I] [LinearOrder I] [Zero I]
def upper (c : Bool) (i j : I) : Prop :=
  i ≤ j ∧ ¬(c = true ∧ i = 0 ∧ j = 0)

open scoped Classical in
def boxWeight (c : Bool) (g : I → I → ℝ) (i j : I) :=
  if upper c i j then g i j else 0

theorem count_twice (c : Bool) (g : I → I → ℝ) (hg : ∀ i j, g i j = g j i) :
    2*(∑ i, ∑ j, boxWeight c g i j) =
      (∑ i, ∑ j, g i j) + (∑ i, g i i) - (if c then 2*g 0 0 else 0) := by
  have e (i j : I) : boxWeight c g i j + boxWeight c g j i =
      g i j + (if i=j then g i i else 0) -
      (if c ∧ i=0 ∧ j=0 then 2*g 0 0 else 0) := by
    by_cases h : i = j
    · subst j; by_cases h : i = 0 <;> cases c <;> simp [boxWeight,upper,h]; ring
    rcases lt_or_gt_of_ne h with a|a
    · have ne : ¬(i=0 ∧ j=0) := fun l => h (l.1.trans l.2.symm)
      simp [boxWeight,upper,h,a.le,not_le.mpr a,ne]
    · have ne : ¬(i=0 ∧ j=0) := fun l => h (l.1.trans l.2.symm)
      have en : ¬(j=0 ∧ i=0) := fun l => ne l.symm
      simp [boxWeight,upper,h,a.le,not_le.mpr a,ne,en,hg j i]
  have eq := Finset.sum_congr (s₁:=univ) rfl
    fun i _ => Finset.sum_congr (s₁:=univ) rfl fun j _ => e i j
  simp only [sum_add_distrib,sum_sub_distrib] at eq
  rw [Finset.sum_comm (f:=fun i j => boxWeight c g j i),← two_mul] at eq
  rw [eq]
  cases c <;> simp [ite_and]


private theorem aggregate {w r t M D E S : ℝ} (c : Bool) (hw : 3 ≤ w)
    (hr : 2*r=w*(w+1)-2*(if c then 1 else 0))
    (ht : t=weight c w)
    (h1 : (1-t)*w*D + t*M ≤ (1-t)*w*S+t*S^2)
    (h2 : M ≤ (w-1)*D+w*E) :
    M + D - (if c then 2*E else 0) ≤ 2*r*psi t (S/w) := by
  have hp : 0 < w := by linarith
  have hr' : 0 < 2*r := by cases c <;> norm_num at hr <;> nlinarith
  have eta : (2*r / w^2)*t = 1-2*(if c then 1 else 0)/w := by
    have hrr : 0 < r := by linarith
    rw [ht,weight,← hr]
    field_simp
  have iden : (2*r / w^2)*((1-t)*w*S+t*S^2) = 2*r*psi t (S/w) := by
    unfold psi
    field_simp
  rw [← iden]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have x : (2*r / w^2)*((1-t)*w*D+t*M) =
      ((2*r/w)-(2*r/w^2)*t*w)*D + (2*r/w^2)*t*M := by field_simp
  rw [x,eta,hr]
  cases c
  · norm_num
    apply le_of_eq
    field_simp
    ring
  · norm_num
    field_simp
    linarith

theorem estimate (c : Bool) (t r : ℝ) (u : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hw : 3 ≤ (Fintype.card I:ℝ))
    (hr : 2*r=(Fintype.card I:ℝ)*(Fintype.card I+1)-2*(if c then 1 else 0))
    (ht : t = weight c (Fintype.card I)) :
    ∑ i, ∑ j, boxWeight c (fun i j => psi t (min (u i) (u j))) i j ≤
      r*psi t ((∑ i, u i)/Fintype.card I) := by
  let w : ℝ := Fintype.card I
  let g (i j : I) := psi t (min (u i) (u j))
  let v (i : I) := psi t (u i)
  have tt : 0 ≤ t ∧ t ≤ 1 := ht.symm ▸ weight_range hw c
  have h (i j : I) :
      (1-t)*(v i+v j) + 2*t*g i j ≤ (1-t)*(u i+u j)+2*t*(u i*u j) :=
    coupled tt.1 tt.2 (hu i) (hu' i) (hu j) (hu' j)
  have h1 : (1-t)*w*(∑ i, v i) + t*(∑ i, ∑ j, g i j) ≤
      (1-t)*w*(∑ i, u i)+t*(∑ i, u i)^2 := by
    have a := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at a
    rw [← sum_mul] at a
    dsimp only [w]
    linarith
  have h2 : (∑ i, ∑ j, g i j) ≤ (w-1)*(∑ i, v i) + w*v 0 := by
    have a (i : I) : ∑ j, g i j ≤ (w-1)*v i+v 0 := by
      calc
        _ ≤ ∑ j : I, (v i + if j=0 then v 0-v i else 0) := by
          apply sum_le_sum
          intro j _
          by_cases h : j=0
          · subst j
            rw [ite_eq_left rfl,add_sub_cancel]
            exact psi_mono tt.1 tt.2 (le_min (hu _) (hu _)) (min_le_right _ _)
          · rw [ite_eq_right h,add_zero]
            exact psi_mono tt.1 tt.2 (le_min (hu _) (hu _)) (min_le_left _ _)
        _ = _ := by simp [sum_add_distrib,w]; ring
    simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,w] using
      sum_le_sum (s:=univ) fun i _ => a i
  have hg : 2*(∑ i, ∑ j, boxWeight c g i j) =
      (∑ i, ∑ j, g i j)+(∑ i, v i) - (if c then 2*v 0 else 0) := by
    rw [count_twice c g (fun i j => by simp [g,min_comm])]
    simp [g,v]
  have concl := aggregate c hw hr ht h1 h2
  change (∑ i, ∑ j, boxWeight c g i j) ≤ _
  linarith

end Estimate

theorem double_count (d : ℕ) (c : Bool) :
    2*(count d c:ℝ) = ((d+2:ℕ):ℝ)*(((d+2:ℕ):ℝ)+1)-2*(if c then 1 else 0) := by
  have ev : 2 ∣ (d+2)*(d+3) := by
    by_cases h : 2 ∣ d+2
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega) _
  have big : 1 ≤ (d+2)*(d+3)/2 := by
    have : 2 ≤ (d+2)*(d+3) := by nlinarith
    omega
  cases c <;> simp only [count,Bool.false_eq_true,ite_false,ite_true,tsub_zero]
  · rw [Nat.cast_div_charZero ev,Nat.cast_mul]
    push_cast
    ring
  · rw [Nat.cast_sub big,Nat.cast_div_charZero ev,Nat.cast_mul]
    push_cast
    ring

abbrev Word (d n : ℕ) := Fin n → Index d
abbrev Array2 (K : Type) (d n : ℕ) := Word d n → Word d n → K
variable {d n : ℕ} {K : Type} [Field K]

/-- The tensor basis consists of indicators of boxes. Each coordinate is
an unordered pair and the centered form excludes (0,0). -/
def inSlice (c : Bool) (F : Array2 K d n) : Prop :=
  (∀ x y x' y', (∀ i, s(x i,y i) = s(x' i,y' i)) → F x y = F x' y') ∧
  (c = true → ∀ x y, (∃ i, (x i).val = 0 ∧ (y i).val = 0) → F x y = 0)

def headPart (W : Submodule K (Word d (n+1) → K)) (a : Index d) : W →ₗ[K] (Word d n → K) where
  toFun v x := v.val (Fin.cons a x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def subBlock (S : Submodule K (Array2 K d (n+1))) (u : Index d × Index d) :
    S →ₗ[K] Array2 K d n where
  toFun F x y := F.val (Fin.cons u.1 x) (Fin.cons u.2 y)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def order (u : Index d × Index d) : ℕ ×ₗ ℕ := toLex (u.1.val+u.2.val,u.1.val)

theorem order_inj : Function.Injective (order (d:=d)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  simp [order] at h
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

variable {c : Bool} {S : Submodule K (Array2 K d (n+1))}
  {W : Submodule K (Word d (n+1) → K)}
  (hS : ∀ F ∈ S, inSlice c F)
  (hW : ∀ F ∈ S, ∀ y, (fun x => F x y) ∈ W)

include hS in
theorem swap_head (F : S) (i j : Index d) :
    subBlock S (i,j) F = subBlock S (j,i) F := by
  funext x y
  apply (hS F F.property).1
  intro k
  cases k using Fin.cases <;> simp [Sym2.eq_swap]

include hS in
theorem diag_layer (i j : Index d) (e : ¬upper c i j) :
    layer (subBlock S) order (i,j) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  change subBlock S (i,j) F = 0
  by_cases h : i ≤ j
  · have a := not_not.mp (fun v => e ⟨h,v⟩)
    obtain ⟨hc,rfl,rfl⟩ := a
    funext x y
    exact (hS F F.property).2 hc _ _ ⟨0,by simp⟩
  rw [swap_head hS]
  exact hF (j,i) (show order (j,i) < order (i,j) from
    Prod.Lex.lt_iff.mpr (Or.inr ⟨Nat.add_comm _ _,(show j.val < i.val from lt_of_not_ge h)⟩))

include hS in
theorem tail_slice (i j : Index d) (F : Array2 K d n)
    (hf : F ∈ layer (subBlock S) order (i,j)) : inSlice c F := by
  obtain ⟨G,_,rfl⟩ := hf
  constructor
  · intro x y u v eq
    apply (hS _ G.property).1
    intro k
    cases k using Fin.cases <;> simp [eq]
  · rintro hc x y ⟨a,hx,hy⟩
    exact (hS _ G.property).2 hc _ _ ⟨a.succ,by simp [hx,hy]⟩

include hW hS in
theorem tail_image (i j : Index d) (F : Array2 K d n)
    (hf : F ∈ layer (subBlock S) order (i,j)) (y : Word d n) :
    (fun x => F x y) ∈ layer (headPart W) id i ⊓ layer (headPart W) id j := by
  obtain ⟨G,hG,rfl⟩ := hf
  have half (a b : Index d) (e : a.val+b.val=i.val+j.val) :
      (fun x => subBlock S (a,b) G x y) ∈ layer (headPart W) id a := by
    refine ⟨⟨_,hW _ G.property (Fin.cons b y)⟩,?_,rfl⟩
    intro l hl
    change l < a at hl
    have zero := hG (l,b) (show order (l,b) < order (i,j) from
      Prod.Lex.lt_iff.mpr (Or.inl (show l.val+b.val < i.val+j.val from
        (Nat.add_lt_add_right (show l.val < a.val from hl) b).trans_eq e)))
    funext x
    exact congrFun (congrFun zero x) y
  refine ⟨half i j rfl,?_⟩
  rw [swap_head hS]
  exact half _ _ (Nat.add_comm _ _)


theorem dim_heads (W : Submodule K (Word d (n+1) → K)) :
    (∑ i, finrank K (layer (headPart W) id i)) = finrank K W := by
  apply split_dim _ _ Function.injective_id
  intro v hv
  apply Subtype.ext
  funext x
  obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Index d)).surjective x
  exact congrFun (hv a) y

theorem dim_blocks (S : Submodule K (Array2 K d (n+1))) :
    (∑ u, finrank K (layer (subBlock S) order u)) = finrank K S := by
  apply split_dim _ _ order_inj
  intro v hv
  apply Subtype.ext
  funext x y
  obtain ⟨⟨a,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Index d)).surjective x
  obtain ⟨⟨b,s⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Index d)).surjective y
  exact congrFun (congrFun (hv (a,b)) t) s

theorem ratio_le (W : Submodule K (Word d n → K)) :
    (finrank K W : ℝ) / ((d+2 : ℕ):ℝ)^n ≤ 1 := by
  have e : finrank K W ≤ (d+2)^n := by
    simpa [Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using W.finrank_le
  rw [div_le_one (by positivity)]
  exact_mod_cast e

theorem empty_power (t : ℝ) (S : Submodule K (Array2 K d 0))
    (W : Submodule K (Word d 0 → K)) (hw : ∀ F ∈ S, ∀ y, (fun x => F x y) ∈ W) :
    (finrank K S:ℝ) ≤ psi t (finrank K W) := by
  have le : finrank K W ≤ 1 := by
    simpa [Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using W.finrank_le
  rcases Nat.eq_zero_or_pos (finrank K W) with h | h
  · have h0 : W = ⊥ := Submodule.finrank_eq_zero.mp h
    have hs : S = ⊥ := by
      apply eq_bot_iff.mpr
      intro F hF
      funext x y
      have e := hw F hF y
      rw [h0,Submodule.mem_bot] at e
      exact congrFun e x
    rw [hs,h,finrank_bot]
    simp [psi]
  · have top : finrank K S ≤ 1 := by
      simpa [Array2,Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using S.finrank_le
    rw [show finrank K W = 1 by omega]
    simpa [psi] using (show (finrank K S:ℝ) ≤ 1 by exact_mod_cast top)


/-- Image-restricted slice count, for a subspace of arrays over any field.
Word length is unrestricted. We use the two values of tau in Appendix C. -/
theorem restricted (hd : 1 ≤ d) (c : Bool) (n : ℕ)
    (S : Submodule K (Array2 K d n)) (W : Submodule K (Word d n → K))
    (hs : ∀ F ∈ S, inSlice c F) (hw : ∀ F ∈ S, ∀ y, (fun x => F x y) ∈ W) :
    (finrank K S : ℝ) ≤ (count d c : ℝ)^n * psi (weight c (d+2:ℕ))
      ((finrank K W:ℝ) / ((d+2 : ℕ):ℝ)^n) := by
  induction n with
  | zero => simpa only [pow_zero,one_mul,div_one] using empty_power (weight c (d+2:ℕ)) S W hw
  | succ n ih =>
    let w : ℝ := (d+2:ℕ)
    let t := weight c w
    let r : ℝ := count d c
    let V (i : Index d) := layer (headPart W) id i
    let u (i : Index d) := (finrank K (V i):ℝ) / w^n
    let g (i j : Index d) := psi t (min (u i) (u j))
    have ew : 3 ≤ w := by unfold w; exact_mod_cast (show 3 ≤ d+2 by omega)
    have cw : (Fintype.card (Index d) : ℝ) = w := by simp [Index,w]
    have rpos : 0 ≤ r := by unfold r; positivity
    have wpos : 0 < w := by linarith
    have tt := weight_range ew c
    have key (i j : Index d) :
        (finrank K (layer (subBlock S) order (i,j)):ℝ) ≤ r^n * boxWeight c g i j := by
      unfold boxWeight
      split
      · let P := V i ⊓ V j
        have m : (finrank K P:ℝ) / w^n ≤ min (u i) (u j) := by
          apply le_min
          · exact div_le_div_of_nonneg_right
              (by exact_mod_cast (Submodule.finrank_mono (show P ≤ V i from inf_le_left)))
              (by positivity)
          · exact div_le_div_of_nonneg_right
              (by exact_mod_cast (Submodule.finrank_mono (show P ≤ V j from inf_le_right)))
              (by positivity)
        exact (ih _ P (tail_slice hs i j) (tail_image hs hw i j)).trans
          (mul_le_mul_of_nonneg_left (psi_mono tt.1 tt.2 (by positivity) m) (by positivity))
      · rename_i e
        rw [diag_layer hs i j e,finrank_bot]
        simp
    have su : (∑ i, u i) / w = (finrank K W:ℝ) / w^(n+1) := by
      unfold u V
      rw [← sum_div,← Nat.cast_sum,dim_heads,div_div,pow_succ]
    have tail : (∑ i, ∑ j, boxWeight c g i j) ≤ r * psi t ((∑ i, u i)/w) := by
      have h := estimate c t r u (by intro i; unfold u; positivity) (fun i => ratio_le (V i))
        (by rw [cw]; exact ew) (by rw [cw]; exact double_count d c) (by rw [cw])
      rw [cw] at h
      exact h
    rw [su] at tail
    have k := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => key i j
    simp only [← Finset.mul_sum,← Nat.cast_sum] at k
    rw [← dim_blocks S,Fintype.sum_prod_type]
    refine k.trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left tail (by positivity)


abbrev Box (d : ℕ) (c : Bool) (n : ℕ) := Fin n → Slot d c

/-- The scalar extension of the integer box indicators. -/
def expand (d : ℕ) (c : Bool) (n : ℕ) : (Box d c n → K) →ₗ[K] Array2 K d n where
  toFun a x y := ∑ b, (words (block d c) n b x y : K) * a b
  map_add' a b := by funext x y; simp [mul_add,sum_add_distrib]
  map_smul' a v := by funext x y; simp [mul_sum,mul_left_comm]

theorem expanded (a : Box d c n → K) : inSlice c (expand d c n a) := by
  constructor
  · intro x y x' y' h
    simp [expand,words,block,h]
  · rintro rfl x y ⟨i,hi,hj⟩
    apply sum_eq_zero
    intro b _
    have e : block d true (b i) (x i) (y i) = 0 := by
      have hne : s((0:Index d),0) ≠ (b i).val := fun h => (b i).property ⟨rfl,h.symm⟩
      have hi' : x i = 0 := Fin.ext hi
      have hj' : y i = 0 := Fin.ext hj
      simp [hi',hj',block,hne]
    have e' : words (block d true) n b x y = 0 := prod_eq_zero (mem_univ i) e
    rw [e',Int.cast_zero,zero_mul]

theorem faithful (d : ℕ) (c : Bool) (n : ℕ) :
    Function.Injective (expand d c n (K:=K)) := by
  have eq (b : Box d c n) : ∃ x y, ∀ a : Box d c n → K, expand d c n a x y = a b := by
    have surj (s : Sym2 (Index d)) : ∃ x y, s(x,y) = s := by
      induction s using Sym2.inductionOn with
      | _ x y => exact ⟨x,y,rfl⟩
    choose x y h using fun i => surj (b i).val
    refine ⟨x,y,fun a => ?_⟩
    change ∑ t, (words (block d c) n t x y : K) * a t = a b
    rw [sum_eq_single b]
    · simp [words,block,h]
    · intro t _ ht
      have ne : ∃ i, b i ≠ t i := Function.ne_iff.mp (Ne.symm ht)
      obtain ⟨i,hi⟩ := ne
      have e : words (block d c) n t x y = 0 := by
        unfold words
        refine prod_eq_zero (mem_univ i) ?_
        simp [block,h,show (b i).val ≠ (t i).val from fun p => hi (Subtype.ext p)]
      rw [e,Int.cast_zero,zero_mul]
    · simp
  intro a b h
  funext i
  obtain ⟨x,y,g⟩ := eq i
  rw [← g a,← g b,h]

variable {q : ℕ}

def push (c : Bool) (Z : (Word d n → K) →ₗ[K] (Fin q → K)) :
    (Box d c n → K) →ₗ[K] (Word d n → Fin q → K) where
  toFun a y := Z (fun x => expand d c n a x y)
  map_add' a b := by
    funext y
    simp only [map_add,Pi.add_apply]
    exact Z.map_add (fun x => expand d c n a x y) (fun x => expand d c n b x y)
  map_smul' a b := by
    funext y
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    exact Z.map_smul a (fun x => expand d c n b x y)

theorem kernel_bound (hd : 1 ≤ d) (c : Bool) (Z : (Word d n → K) →ₗ[K] (Fin q → K)) :
    (finrank K (LinearMap.ker (push c Z)) : ℝ) ≤
      (count d c : ℝ)^n * psi (weight c (d+2:ℕ))
        ((finrank K (LinearMap.ker Z):ℝ) / ((d+2 : ℕ):ℝ)^n) := by
  let X := LinearMap.ker (push c Z)
  let f := (expand d c n (K:=K)).domRestrict X
  have e : Function.Injective f := fun a b h => Subtype.ext (faithful d c n h)
  rw [← show finrank K (LinearMap.range f) = finrank K X from LinearMap.finrank_range_of_inj e]
  apply restricted hd
  · rintro _ ⟨v,rfl⟩
    exact expanded _
  · rintro _ ⟨v,rfl⟩ y
    exact congrFun (show push c Z v.val = 0 from v.property) y

private theorem arithmetic {w t l r u z k a b : ℝ} (hw : 0 < w)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (rank : z+u=w) (rk : a+b=r) (codim : b ≤ r*psi t (u/w))
    (capacity : (k+4)*w ≤ l*r) (threshold : w ≤ k*t) :
    z*(k+u)+4*z ≤ l*a := by
  have e : 1-psi t (u/w) = z/w*(1+t*(u/w)) := by
    rw [show z=w-u by linarith,psi]
    field_simp
    ring
  have p : u ≤ k*(t*(u/w)) := by
    have m := mul_le_mul_of_nonneg_right threshold hu
    field_simp
    linarith
  calc
    _ ≤ (k+4)*z*(1+t*(u/w)) := by
      have h := mul_le_mul_of_nonneg_left p hz
      have nn : 0 ≤ z*t*(u/w) := by positivity
      linarith
    _ = (k+4)*w*(1-psi t (u/w)) := by rw [e]; field_simp
    _ ≤ l*r*(1-psi t (u/w)) := mul_le_mul_of_nonneg_right capacity (by rw [e]; positivity)
    _ = l*(r-r*psi t (u/w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hl

/-- The uniform codimension estimate for every field and word length.
The rank of the push map counts the independent annihilator equations
per label for a given test Z. -/
theorem local_rank {l : ℕ} (hd : 1 ≤ d) (c : Bool)
    (Z : (Word d n → K) →ₗ[K] (Fin q → K))
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    let z := finrank K (LinearMap.range Z)
    z*(q+((d+2)^n-z))+4*z ≤ l*finrank K (LinearMap.range (push c Z)) := by
  intro z
  let u := finrank K (LinearMap.ker Z)
  have h : z+u=(d+2)^n := by
    simpa [Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using
      Z.finrank_range_add_finrank_ker
  have hk : finrank K (LinearMap.range (push c Z)) + finrank K (LinearMap.ker (push c Z)) =
      (count d c)^n := by
    simpa only [Box,slots,count,Module.finrank_pi,Fintype.card_fun,Fintype.card_fin] using
      (push c Z).finrank_range_add_finrank_ker
  have t := (weight_range (show (3:ℝ) ≤ ((d+2:ℕ):ℝ) by exact_mod_cast
    (show 3 ≤ d+2 by omega)) c).1
  rw [show (d+2)^n-z=u by omega]
  have ho := arithmetic (w:=((d+2:ℕ):ℝ)^n) (r:=(count d c:ℝ)^n)
    (z:=(z:ℝ)) (u:=(u:ℝ)) (k:=(q:ℝ)) (l:=(l:ℝ))
    (a:=(finrank K (LinearMap.range (push c Z)):ℝ))
    (by positivity) t (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast h) (by exact_mod_cast hk) (kernel_bound hd c Z)
    (by exact_mod_cast capacity) (by simpa only [Nat.cast_pow] using threshold)
  exact_mod_cast ho

end IntegralSlices.RestrictedImage
