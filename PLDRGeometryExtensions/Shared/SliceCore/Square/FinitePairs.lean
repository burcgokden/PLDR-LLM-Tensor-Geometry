module
public import SliceCore.Square.Budget

/-! Finite incidence counting in the square sieve. Relative dimensions
are cleared before using the integer cardinality inequalities. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Bounds
open Finset Module Submodule RestrictedImage Joint Rectangular Research Research.Square
variable {K : Type} [Field K] [Fintype K] {d n : ℕ} {c : Bool}

abbrev Batch (d n : ℕ) (c : Bool) := Fin (samples d n c) × Fin 6
abbrev Trials (K : Type) [Field K] (d n : ℕ) (c : Bool) := OtherTests K d n (size d n) c
abbrev Coeff (K : Type) (d n : ℕ) (c : Bool) := Box d c n → K

def images (a : Batch d n c → Coeff K d n c) : Space K d n :=
  univ.sup fun i => LinearMap.range (Records.op (expand d c n (a i)))

abbrev goodTuples (c : Bool) (Z : Test K d n (size d n)) (w : ℕ) :=
  {a : Batch d n c → Kernel c Z // threshold d c*w ≤ (dimAt c Z a univ : ℝ)}

structure Survey (Z : Trials K d n c) (v w : ℕ) : Prop where
  v_pos : 1 ≤ v
  v_le : v ≤ size d n
  w_pos : 1 ≤ w
  w_le : w + finrank K (LinearMap.range Z.val) ≤ size d n
  ranks : ∀ a : Kernel c Z.val, finrank K (LinearMap.range (Joint.action c Z.val a)) ≤ v
  budget : Budget d n c (finrank K (LinearMap.range Z.val)) (finrank K (Kernel c Z.val)) v w
  many : Fintype.card K ^ ((6*samples d n c)*finrank K (Kernel c Z.val)) ≤
    2 * Nat.card (goodTuples c Z.val w)

abbrev Ann (K : Type) [Field K] (d n t : ℕ) (U : Space K d n) :=
  {Z : Test K d n (size d n) // U ≤ LinearMap.ker Z ∧ finrank K (LinearMap.range Z) = t}

theorem annihilators (U : Space K d n) (t g : ℕ) (ht : t + g ≤ size d n)
    (hg : g ≤ finrank K U) :
    Nat.card (Ann K d n t U) ≤
      4 * Fintype.card K ^ (t*(size d n+(size d n-g-t))) := by
  classical
  obtain ⟨J,e,h⟩ := free_coords U
  have hu := U.finrank_quotient_add_finrank
  rw [word_dim, ← e] at hu
  let F : Ann K d n t U → Stratum K (J → K) (Fin (size d n) → K) t :=
    fun Z => ⟨Z.val.comp (extend K J), by rw [range_restrict h _ Z.property.1,Z.property.2]⟩
  have inj : Function.Injective F := by
    intro A B he
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,hv,y,rfl⟩ := decompose h x
    rw [map_add,map_add,show A.val v = 0 from A.property.1 hv,
      show B.val v = 0 from B.property.1 hv,zero_add,zero_add]
    exact LinearMap.congr_fun (congrArg Subtype.val he) y
  have := Module.finite_of_finite K (M:=((J → K) →ₗ[K] (Fin (size d n) → K)))
  by_cases ne : Nonempty (Ann K d n t U)
  · have hj : t ≤ finrank K (J → K) := (F ne.some).property ▸
      LinearMap.finrank_range_le (F ne.some).val
    refine (Nat.card_le_card_of_injective _ inj).trans ((rank_bound t hj).trans ?_)
    simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right Fintype.card_pos
    exact Nat.mul_le_mul_left _ (by omega)
  have : IsEmpty (Ann K d n t U) := not_nonempty_iff.mp ne
  simp

abbrev Small (K : Type) [Field K] (d n : ℕ) (c : Bool) (v : ℕ) :=
  {a : Coeff K d n c // finrank K (LinearMap.range (Records.op (expand d c n a))) ≤ v}

def listImages {v : ℕ} (a : Batch d n c → Small K d n c v) : Space K d n :=
  images (fun i => (a i).val)

abbrev Eligible (K : Type) [Field K] (d n : ℕ) (c : Bool) (v g : ℕ) :=
  {a : Batch d n c → Small K d n c v // g ≤ finrank K (listImages a)}

theorem small_count (hd : 1 ≤ d) (hn : 12 ≤ n) (v : ℕ) :
    Nat.card (Small K d n c v) ^ size d n ≤
      Fintype.card K ^ min (3*v*measured d n false) (measured d n c * size d n) := by
  classical
  have mono : Monotone (fun x : ℕ => Fintype.card K ^ x) := fun _ _ e => Nat.pow_le_pow_right Fintype.card_pos e
  rw [mono.map_min]
  apply le_min
  · let s := univ.filter fun a : Coeff K d n c =>
      finrank K (LinearMap.range (Records.op (expand d c n a))) ≤ v
    have e : Nat.card (Small K d n c v) ≤ s.card := by
      simpa using (Nat.card_le_card_of_injective
        (fun a : Small K d n c v => (⟨a.val,by simp [s,a.property]⟩:s))
        (fun _ _ e => Subtype.ext (congrArg (fun a : s => a.val) e)))
    exact (Nat.pow_le_pow_left e _).trans (Records.low_rank hd (by omega) c v s
      fun a ha => (mem_filter.mp ha).2)
  · rw [pow_mul]
    apply Nat.pow_le_pow_left
    have h := Nat.card_le_card_of_injective (fun z : Small K d n c v => z.val) Subtype.val_injective
    simpa only [Coeff,Box,Nat.card_fun,Nat.card_eq_fintype_card (α:=K),
      Nat.card_eq_fintype_card (α:=Fin n),Fintype.card_fin,slots,measured,count,
      Nat.card_eq_fintype_card (α:=Slot d c)] using h

set_option maxHeartbeats 1000000 in
theorem double_count {A : Type} [Fintype A] {t h v w g : ℕ}
    (f : A → Trials K d n c) (inj : Function.Injective f)
    (ht : ∀ a, finrank K (LinearMap.range (f a).val) = t)
    (hh : ∀ a, finrank K (Kernel c (f a).val) = h)
    (hs : ∀ a, Survey (f a) v w) (hg : g = ⌈threshold d c * w⌉₊)
    (htg : t + g ≤ size d n) :
    Nat.card A * Fintype.card K ^ ((6*samples d n c)*h) ≤
      8 * Nat.card (Small K d n c v) ^ (6*samples d n c) *
        Fintype.card K ^ (t*(size d n+(size d n-g-t))) := by
  classical
  have := Module.finite_of_finite K (M:=Test K d n (size d n))
  let E := Eligible K d n c v g
  let J := Σ a : A, goodTuples c (f a).val w
  let U (a : E) := listImages a.val
  let F (a : J) : E := ⟨fun i => ⟨(a.2.val i).val,(hs a.1).ranks (a.2.val i)⟩,
    hg.symm ▸ Nat.ceil_le.mpr a.2.property⟩
  let G (a : J) : Ann K d n t (U (F a)) := ⟨(f a.1).val,
    Finset.sup_le (fun i _ => into_ker c _ (a.2.val i)),ht a.1⟩
  let map : J → Σ a : E, Ann K d n t (U a) := fun a => ⟨F a,G a⟩
  have inj' : Function.Injective map := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ e
    have e₁ : a = a' := inj (Subtype.ext (congrArg (fun z => z.2.val) e))
    subst a'
    have e₂ : F ⟨a,b⟩ = F ⟨a,b'⟩ := congrArg Sigma.fst e
    congr 1
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun z => (z.val i).val) e₂))
  let _ := Fintype.ofFinite E
  have bound : Nat.card E ≤ Nat.card (Small K d n c v) ^ (6*samples d n c) := by
    have e := Nat.card_le_card_of_injective (fun a : E => a.val) Subtype.val_injective
    rw [Nat.card_fun] at e
    simpa only [Nat.card_eq_fintype_card (α:=Batch d n c),Batch,Fintype.card_prod,
      Fintype.card_fin,Nat.mul_comm 6] using e
  calc
    _ ≤ 2 * Nat.card J := by
      unfold J
      rw [Nat.card_sigma,mul_sum,show Nat.card A * Fintype.card K ^ ((6*samples d n c)*h) =
        ∑ _ : A, Fintype.card K ^ ((6*samples d n c)*h) by simp]
      apply sum_le_sum
      intro a _
      simpa only [hh] using (hs a).many
    _ ≤ 2 * Nat.card (Σ a : E, Ann K d n t (U a)) :=
      Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective map inj')
    _ ≤ 2 * (Nat.card E * (4 * Fintype.card K ^ (t*(size d n+(size d n-g-t))))) := by
      rw [Nat.card_sigma]
      apply Nat.mul_le_mul_left
      apply le_trans (sum_le_sum fun a _ => annihilators (U a) t g htg a.property)
      simp
    _ ≤ _ := by
      refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ bound)).trans_eq ?_
      ring

set_option maxHeartbeats 600000 in
theorem natural_count {t h v w g r : ℕ} (hr : r+h = measured d n c)
    (htg : t+g ≤ size d n) (hg : threshold d c * w ≤ g) (hb : Budget d n c t h v w) :
    (6*samples d n c)*min (3*v*measured d n false) (measured d n c * size d n) +
      (t*(size d n+(size d n-g-t)) + size d n/100)*size d n ≤
      ((6*samples d n c)*h + ceiling d c n * r)* size d n := by
  have hu : 0 < (size d n:ℝ) := by unfold size; positivity
  have he : (r:ℝ) + h = measured d n c := by exact_mod_cast hr
  have lim :
      min (3*(v:ℝ)*measured d n false) ((measured d n c:ℝ) * size d n) ≤
        (limit d n c v h+h) * size d n := by
    unfold limit expense
    have mon : Monotone (fun a : ℝ => a * size d n) := fun _ _ e => mul_le_mul_of_nonneg_right e hu.le
    rw [← min_add_add_right,mon.map_min]
    apply min_le_min
    · rw [add_mul,← mul_div_assoc,div_mul_cancel₀ _ hu.ne']
      nlinarith only [show 0 ≤ (h:ℝ)*size d n by positivity]
    rw [sub_add_cancel]
  have rem : t ≤ size d n-g := by omega
  have tn : (t:ℝ)*(size d n + ((size d n:ℝ)-g-t)) ≤
      t*(2*(size d n:ℝ)-t-threshold d c*w) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  unfold Budget at hb
  rw [show (measured d n c:ℝ)-h = r by linarith] at hb
  have e := mul_le_mul_of_nonneg_right hb hu.le
  have e₁ := mul_le_mul_of_nonneg_left lim (show 0 ≤ 6*(samples d n c:ℝ) by positivity)
  have e₂ := mul_le_mul_of_nonneg_right tn hu.le
  apply Nat.cast_le (α:=ℝ) |>.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_min,Nat.cast_ofNat,
    Nat.cast_sub rem,Nat.cast_sub (show g ≤ size d n by omega)]
  linarith only [e,e₁,e₂]

theorem combine_count {p a u b M k gap h r s : ℕ} (hp : 0 < p) (hu : 0 < u)
    (h₁ : a*p^(M*h) ≤ 8*s^M*p^k) (h₂ : s^u ≤ p^b)
    (h₃ : M*b+(k+gap)*u ≤ (M*h + r)*u) :
    a*p^gap ≤ 8*p^r := by
  apply le_of_mul_le_mul_right _ (show 0 < p^(M*h) by positivity)
  rw [mul_right_comm,mul_right_comm 8,mul_assoc 8,← pow_add]
  apply (Nat.pow_le_pow_iff_left hu.ne').mp
  rw [mul_pow,mul_pow 8,← pow_mul p (M*h+r)]
  calc
    _ ≤ (8*s^M*p^k)^u * (p^gap)^u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _)
    _ = 8^u*(s^u)^M*p^((k+gap)*u) := by
      rw [mul_pow,mul_pow,← pow_mul s,mul_comm M u,pow_mul, pow_mul p (k+gap),pow_add,mul_pow]
      ring
    _ ≤ 8^u*(p^b)^M*p^((k+gap)*u) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul p b,mul_assoc,← pow_add,mul_comm b]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp h₃)

abbrev Stats (d n : ℕ) (c : Bool) :=
  Fin (size d n) × Fin (size d n) × Fin (size d n) × Fin (measured d n c)

def label {Z : Trials K d n c} {v w : ℕ} (s : Survey Z v w) : Stats d n c :=
  let t := finrank K (LinearMap.range Z.val)
  let h := finrank K (Kernel c Z.val)
  have tp : 1 ≤ t := rank_pos Z.property.1
  have hp : 1 ≤ h := Nat.pos_of_ne_zero (fun e => Z.property.2 (Submodule.finrank_eq_zero.mp e))
  have hle := dimension_sum c Z.val
  have wl := s.w_le
  have wp := s.w_pos
  have vp := s.v_pos
  have vl := s.v_le
  ⟨⟨t-1,by unfold t; omega⟩,⟨v-1,by omega⟩,⟨w-1,by omega⟩,⟨h-1,by unfold h; omega⟩⟩

theorem label_spec {Z : Trials K d n c} {v w : ℕ} {i : Stats d n c}
    (s : Survey Z v w) (he : label s = i) :
    finrank K (LinearMap.range Z.val) = i.1.val+1 ∧ v = i.2.1.val+1 ∧
    w = i.2.2.1.val+1 ∧ finrank K (Kernel c Z.val) = i.2.2.2.val+1 := by
  subst i
  have tp := rank_pos Z.property.1
  have hp : 1 ≤ finrank K (Kernel c Z.val) :=
    Nat.pos_of_ne_zero (fun e => Z.property.2 (Submodule.finrank_eq_zero.mp e))
  simp only [label,Nat.sub_add_cancel tp,Nat.sub_add_cancel hp,Nat.sub_add_cancel s.v_pos,
    Nat.sub_add_cancel s.w_pos,and_self]

set_option maxHeartbeats 1200000 in
theorem class_bound (hd : 1 ≤ d) (hn : 12 ≤ n)
    (v w : Trials K d n c → ℕ) (hs : ∀ a, Survey a (v a) (w a))
    (i : Stats d n c) :
    let m := ceiling d c n
    let u := size d n
    Nat.card {a : OtherPairs K d n u m c // label (hs a.1) = i} * Fintype.card K^(u/100) ≤
      8 * Nat.card (Sample K d n u m) := by
  classical
  intro m u
  have := Module.finite_of_finite K (M:=Test K d n u)
  have := Module.finite_of_finite K (M:=Dual K (Word d n → Fin u → K))
  let A := {a : Trials K d n c // label (hs a) = i}
  let P := {a : OtherPairs K d n u m c // label (hs a.1) = i}
  let _ := Fintype.ofFinite A
  let f : A → Trials K d n c := Subtype.val
  let t := i.1.val + 1
  let h := i.2.2.2.val + 1
  let V := i.2.1.val + 1
  let W := i.2.2.1.val + 1
  let r := measured d n c - h
  let g := ⌈threshold d c * W⌉₊
  let p := Fintype.card K
  let B := Σ a : A, Fiber (f a).val c m
  have inj : Nat.card P ≤ Nat.card B := by
    let map : P → B := fun z => ⟨⟨z.val.1,z.property⟩,z.val.2⟩
    let back : B → P := fun z => ⟨⟨f z.1,z.2⟩,z.1.property⟩
    exact Nat.card_le_card_of_injective map (Function.LeftInverse.injective (g:=back) fun _ => rfl)
  have spec (a : A) := label_spec (hs (f a)) a.property
  have ht (a : A) : finrank K (LinearMap.range (f a).val) = t := (spec a).1
  have hh (a : A) : finrank K (Kernel c (f a).val) = h := (spec a).2.2.2
  have sv (a : A) : Survey (f a) V W := by
    rw [← show v (f a) = V from (spec a).2.1,← show w (f a) = W from (spec a).2.2.1]
    exact hs (f a)
  have hr : r+h = measured d n c := Nat.sub_add_cancel i.2.2.2.isLt
  have sides : Nat.card P * p^(m*r) ≤ Nat.card A * Nat.card (Sample K d n u m) := by
    apply (Nat.mul_le_mul_right _ inj).trans
    unfold B
    rw [Nat.card_sigma,sum_mul]
    apply le_trans (b:=∑ _ : A, Nat.card (Sample K d n u m))
    · apply sum_le_sum
      intro a _
      apply fiber_size
      have e := dimension_sum c (f a).val
      rw [hh] at e
      apply Nat.mul_le_mul_left
      omega
    simp
  have tests : Nat.card A * p^(u/100) ≤ 8*p^(m*r) := by
    by_cases ha : Nonempty A
    · let a := ha.some
      have tw := (sv a).w_le
      rw [ht] at tw
      have wl : g ≤ W := by
        apply Nat.ceil_le.mpr
        apply mul_le_of_le_one_left (Nat.cast_nonneg _)
        unfold threshold
        apply sub_le_self
        exact div_nonneg (weight_range (show (3:ℝ) ≤ ((d+2:ℕ):ℝ) by
          exact_mod_cast (show 3 ≤ d+2 by omega)) c).1 (by norm_num)
      have tg : t + g ≤ u := by unfold u; omega
      have hb := (sv a).budget
      rw [ht,hh] at hb
      have b := natural_count hr tg (show threshold d c * W ≤ (g:ℝ) from Nat.le_ceil _) hb
      have hpair := double_count f Subtype.val_injective ht hh sv rfl tg
      exact combine_count Fintype.card_pos (show 0 < u by unfold u size; positivity)
        hpair (small_count hd hn V) b
    have : IsEmpty A := not_nonempty_iff.mp ha
    simp
  apply le_of_mul_le_mul_right _ (show 0 < p^(m*r) from pow_pos Fintype.card_pos _)
  change Nat.card P * p^(u/100) * p^(m*r) ≤ _
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ sides).trans ?_
  rw [mul_right_comm, mul_right_comm 8]
  exact Nat.mul_le_mul_right _ tests

/-- The information needed separately for each nonzero test with
nonzero kernel, before counting any pairs. -/
def Sampling (K : Type) [Field K] [Fintype K] (d n : ℕ) (c : Bool) :=
  ∀ Z : Trials K d n c, ∃ v w, Survey Z v w

theorem strata_of_sampling (hd : 1 ≤ d) (hn : 12 ≤ n) (s : Sampling K d n c) :
    Strata K d n c := by
  classical
  choose v w h using s
  let e := Fintype.equivFinOfCardEq (α:=Stats d n c)
    (show Fintype.card (Stats d n c) = (size d n)^3 * count d c ^ n by
      simp only [Stats,Fintype.card_prod,Fintype.card_fin,measured]
      ring)
  refine ⟨fun z => e (label (h z)),?_⟩
  intro i
  simp only [← e.eq_symm_apply]
  exact class_bound hd hn v w h (e.symm i)


end IntegralSlices.Bounds
