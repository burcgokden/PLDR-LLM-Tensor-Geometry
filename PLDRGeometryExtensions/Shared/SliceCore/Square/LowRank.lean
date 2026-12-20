module
public import SliceCore.Square.JointCount
/-! Low-rank slice records for the square criterion. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Records
open Finset Module Submodule RestrictedImage
variable {K : Type} [Field K] {d n : ℕ} {c : Bool}
abbrev Grade (n : ℕ) := Lex (Fin n → ℕ)
def grade (x : Word d n) : Grade n := toLex (fun i => (x i).val)

theorem grade_injective : Function.Injective (grade (d:=d) (n:=n)) := by
  intro x y h
  exact funext fun i => Fin.ext (congrFun (congrArg ofLex h) i)

theorem same_grade {x y u v : Word d n} (h : ∀ i, s(x i,y i) = s(u i,v i)) :
    grade x + grade y = grade u + grade v := by
  apply ofLex.injective
  funext i
  change (x i).val + (y i).val = (u i).val + (v i).val
  rcases Sym2.eq_iff.mp (h i) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  omega

def op (F : Array2 K d n) : (Word d n → K) →ₗ[K] (Word d n → K) :=
  Matrix.toLin' (Matrix.of F)

theorem column (F : Array2 K d n) (y : Word d n) :
    (fun x => F x y) ∈ LinearMap.range (op F) := by
  refine ⟨Pi.single y 1,?_⟩
  funext x
  change (∑ i, F x i * (Pi.single y 1 : Word d n → K) i) = F x y
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp
  intro i _ hi
  simp [hi]

theorem row {F : Array2 K d n} (h : inSlice c F) (x : Word d n) :
    F x ∈ LinearMap.range (op F) := by
  have e : F x = fun y => F y x := funext fun y => h.1 _ _ _ _ fun _ => Sym2.eq_swap
  rw [e]
  exact column F x

def Pivot (U : Joint.Space K d n) (x : Word d n) : Prop :=
  ∃ f ∈ U, (∀ u, grade u < grade x → f u = 0) ∧ f x ≠ 0

open scoped Classical in
def pivots (U : Joint.Space K d n) := univ.filter (Pivot U)

theorem pivot_le (U : Joint.Space K d n) : (pivots U).card ≤ finrank K U := by
  classical
  let g (x : Word d n) := (LinearMap.proj x : (Word d n → K) →ₗ[K] K).comp U.subtype
  have h := split_dim g grade grade_injective (fun f hf => Subtype.ext (funext fun x => hf x))
  rw [← h]
  have hl (x : Word d n) (hx : x ∈ pivots U) : 1 ≤ finrank K (layer g grade x) := by
    obtain ⟨v,hv,hz,hn⟩ := (mem_filter.mp hx).2
    have he : v x ∈ layer g grade x := ⟨⟨v,hv⟩,hz,rfl⟩
    by_contra! bad
    rw [Submodule.finrank_eq_zero.mp (show finrank K (layer g grade x) = 0 by omega),mem_bot] at he
    exact hn he
  calc
    _ = ∑ _ ∈ pivots U, 1 := by simp
    _ ≤ ∑ x ∈ pivots U, finrank K (layer g grade x) := sum_le_sum hl
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- A nonpivot coordinate is determined by earlier coordinates on U. -/
theorem predict (U : Joint.Space K d n) (x : Word d n) (hx : x ∉ pivots U) :
    ∃ p : (Word d n → K) →ₗ[K] K, (∀ f ∈ U, p f = f x) ∧
      ∀ f g, (∀ u, grade u < grade x → f u = g u) → p f = p g := by
  classical
  let J := {u : Word d n // grade u < grade x}
  let read : (Word d n → K) →ₗ[K] (J → K) :=
    LinearMap.pi fun i => LinearMap.proj i.val
  let T := read.comp U.subtype
  obtain ⟨u,hu⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨f,hf⟩ := u.exists_extend
  let p := (LinearMap.proj x : (Word d n → K) →ₗ[K] K).comp (U.subtype.comp (f.comp read))
  refine ⟨p,?_,fun v w h => ?_⟩
  · intro v hv
    let b : U := ⟨v,hv⟩
    let a := T.rangeRestrict b
    have hz : T (u a) = read v := congrArg Subtype.val (LinearMap.congr_fun hu a)
    have he : f (read v) = u a := LinearMap.congr_fun hf a
    change (f (read v)).val x = v x
    rw [he]
    by_contra hn
    apply hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,(u a).val - v,U.sub_mem (u a).property hv,?_,sub_ne_zero.mpr hn⟩
    intro j hj
    exact sub_eq_zero.mpr (congrFun hz ⟨j,hj⟩)
  · have he : read v = read w := funext fun j => h j.val j.property
    change (f (read v)).val x = (f (read w)).val x
    rw [he]

theorem combine_rows {G : Array2 K d n} (h : inSlice c G) (p : (Word d n → K) →ₗ[K] K) :
    (fun j => p (fun i => G i j)) ∈ LinearMap.range (op G) := by
  have he : (fun j => p (fun i => G i j)) = ∑ i, p (Pi.single i 1) • G i := by
    funext j
    have e : (fun i => G i j) = ∑ i, G i j • (Pi.single i 1 : Word d n → K) := by
      funext k
      rw [Finset.sum_apply,sum_eq_single_of_mem k (mem_univ _)]
      · simp
      intro i _ hi
      simp [Ne.symm hi]
    rw [e,map_sum,Finset.sum_apply]
    simp [mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row h i)

theorem leading {F G : Array2 K d n} (hg : inSlice c G)
    {x y : Word d n} (hd : F x y ≠ G x y)
    (hle : ∀ i j, grade i + grade j < grade x + grade y → F i j = G i j) :
    x ∈ pivots (LinearMap.range (op F)) ∨ y ∈ pivots (LinearMap.range (op G)) := by
  classical
  by_cases hx : x ∈ pivots (LinearMap.range (op F))
  · exact Or.inl hx
  obtain ⟨p,hp,he⟩ := predict _ _ hx
  have eq (j : Word d n) (hj : grade j ≤ grade y) : p (fun i => G i j) = F x j := by
    rw [← hp _ (column F j)]
    exact he _ _ fun i hi => (hle i j (add_lt_add_of_lt_of_le hi hj)).symm
  refine Or.inr (mem_filter.mpr ⟨mem_univ _,(fun j => p fun i => G i j) - G x,
    Submodule.sub_mem _ (combine_rows hg p) (row hg x),?_,?_⟩)
  · intro j hj
    exact sub_eq_zero.mpr ((eq j hj.le).trans (hle x j (add_lt_add_right hj _)))
  change p (fun i => G i y) - G x y ≠ 0
  rw [eq y le_rfl]
  exact sub_ne_zero.mpr hd

/-- The record keeps a whole box only when every orientation meets J. -/
def Keep (J : Finset (Word d n)) (x y : Word d n) : Prop :=
  ∀ u v : Word d n, (∀ i, s(x i,y i) = s(u i,v i)) → u ∈ J ∨ v ∈ J

def book (K : Type) [Field K] (J : Finset (Word d n)) : Submodule K (Array2 K d n) where
  carrier := {F | inSlice false F ∧ ∀ x ∉ J, ∀ y ∉ J, F x y = 0}
  zero_mem' := ⟨⟨by intros; rfl,by simp⟩,by intros; rfl⟩
  add_mem' := by
    rintro F G ⟨⟨hf,_⟩,a⟩ ⟨⟨hg,_⟩,b⟩
    refine ⟨⟨fun x y u v e => ?_,by simp⟩,fun x hx y hy => ?_⟩
    · simp [hf x y u v e,hg x y u v e]
    simp [a x hx y hy,b x hx y hy]
  smul_mem' := by
    rintro t F ⟨⟨hf,_⟩,a⟩
    refine ⟨⟨fun x y u v e => ?_,by simp⟩,fun x hx y hy => ?_⟩
    · simp [hf x y u v e]
    simp [a x hx y hy]

open scoped Classical in
def record (J : Finset (Word d n)) (F : Array2 K d n) :=
  fun x y => if Keep J x y then F x y else 0

theorem record_mem (J : Finset (Word d n)) {F : Array2 K d n} (h : inSlice c F) :
    record J F ∈ book K J := by
  classical
  refine ⟨⟨?_,by simp⟩,fun x hx y hy => ?_⟩
  · intro x y u v e
    have hk : Keep J x y ↔ Keep J u v :=
      ⟨fun g a b f => g a b fun i => (e i).trans (f i),
       fun g a b f => g a b fun i => (e i).symm.trans (f i)⟩
    simp only [record,hk,h.1 x y u v e]
  have he : ¬Keep J x y := fun g => (g x y (fun _ => rfl)).elim hx hy
  simp [record,he]

theorem uniquely {J : Finset (Word d n)} {F G : Array2 K d n}
    (hf : inSlice c F) (hg : inSlice c G)
    (ha : pivots (LinearMap.range (op F)) ⊆ J) (hb : pivots (LinearMap.range (op G)) ⊆ J)
    (he : record J F = record J G) : F = G := by
  classical
  by_contra hn
  let D := univ.filter fun z : Word d n × Word d n => F z.1 z.2 ≠ G z.1 z.2
  have non : D.Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hx
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  obtain ⟨⟨x,y⟩,mem,hmin⟩ := D.exists_min_image (fun z => grade z.1 + grade z.2) non
  have hne : F x y ≠ G x y := (mem_filter.mp mem).2
  have hk : Keep J x y := by
    intro u v e
    have hu : F u v ≠ G u v := by rwa [← hf.1 x y u v e,← hg.1 x y u v e]
    refine (leading hg hu ?_).imp (fun h => ha h) (fun h => hb h)
    intro i j hij
    rw [← same_grade e] at hij
    by_contra h
    exact (not_le.mpr hij) (hmin (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact hne (by simpa [record,hk] using congrFun (congrFun he x) y)

def read (K : Type) [Field K] (J : Finset (Word d n)) :
    (Word d n → K) →ₗ[K] (J → K) := LinearMap.pi fun i => LinearMap.proj i.val

def insertAt (K : Type) [Field K] (J : Finset (Word d n)) :
    (J → K) →ₗ[K] (Word d n → K) where
  toFun v x := if h : x ∈ J then v ⟨x,h⟩ else 0
  map_add' := by intro a b; funext x; by_cases h : x ∈ J <;> simp [h]
  map_smul' := by intro t a; funext x; by_cases h : x ∈ J <;> simp [h]

theorem record_restricts {J : Finset (Word d n)} {F : Array2 K d n} (h : F ∈ book K J) :
    Joint.restricts F (LinearMap.ker (read K J)) (LinearMap.range (insertAt K J)) := by
  intro v hv
  refine ⟨fun x => ∑ y, F x.val y * v y,?_⟩
  funext x
  by_cases hx : x ∈ J
  · simp [insertAt,hx]
  simp only [insertAt,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right hx]
  symm
  apply sum_eq_zero
  intro y _
  by_cases hy : y ∈ J
  · have e : v y = 0 := congrFun (show read K J v = 0 from hv) ⟨y,hy⟩
    rw [e,mul_zero]
  rw [h.2 x hx y hy,zero_mul]

theorem length_le (hd : 1 ≤ d) (K : Type) [Field K] (J : Finset (Word d n)) :
    finrank K (book K J) * (d+2)^n ≤ 2 * J.card * (count d false)^n := by
  let X := LinearMap.ker (read K J)
  let Y := LinearMap.range (insertAt K J)
  have hc : finrank K (J → K) = J.card := by simp
  have hx : finrank K ((Word d n → K) ⧸ X) ≤ J.card := by
    have e := (read K J).finrank_range_add_finrank_ker
    have h := X.finrank_quotient_add_finrank
    have p := (LinearMap.range (read K J)).finrank_le
    unfold X at *
    omega
  have hy : finrank K Y ≤ J.card := (insertAt K J).finrank_range_le.trans_eq hc
  have b := (Joint.joint_bounds hd false n (book K J) X Y
    (fun _ h => h.1) (fun _ h => record_restricts h)).1
  have hp : 0 < (count d false:ℝ) := by exact_mod_cast positive d false
  have hw : 0 < ((d+2:ℕ):ℝ)^n := by positivity
  have ea : Joint.beta d false n = 1 := by
    rw [Joint.beta,mul_div_cancel_right₀ _ hp.ne']
    norm_num
  rw [ea,one_mul,Joint.portion,Joint.loss,← add_div] at b
  have le := (div_le_div_iff₀ (pow_pos hp _) hw).mp b
  have lhs : finrank K (book K J) * (d+2)^n ≤ (finrank K Y +
      finrank K ((Word d n → K) ⧸ X)) * (count d false)^n := by exact_mod_cast le
  exact lhs.trans (Nat.mul_le_mul_right _ (by omega))

theorem covering {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {v : ℕ} (h : J.card ≤ v) :
    ∃ f : Fin v → α, J ⊆ univ.image f := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin v) by simpa using h)
  let f := Function.extend e (fun i => i.val) (fun _ => Classical.arbitrary α)
  refine ⟨f,fun i hi => mem_image.mpr ⟨e ⟨i,hi⟩,mem_univ _,?_⟩⟩
  exact e.injective.extend_apply _ _ _

abbrev width (d n : ℕ) := (d+2)^n
def length (d n v : ℕ) := 2 * v * (count d false)^n / width d n

open scoped Classical in
theorem count_fixed [Fintype K] (hd : 1 ≤ d) (c : Bool) (v : ℕ)
    {J : Finset (Word d n)} (hj : J.card ≤ v)
    (s : Finset (Box d c n → K))
    (h : ∀ a ∈ s, pivots (LinearMap.range (op (expand d c n a))) ⊆ J) :
    s.card ≤ Fintype.card K ^ length d n v := by
  classical
  let f (a : s) : book K J := ⟨record J (expand d c n a.val),record_mem J (expanded _)⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (faithful d c n (uniquely (expanded _) (expanded _)
      (h _ a.property) (h _ b.property) (congrArg Subtype.val e)))
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=K)] at b
  refine b.trans (Nat.pow_le_pow_right (Fintype.card_pos) ?_)
  apply (Nat.le_div_iff_mul_le (by unfold width; positivity)).mpr
  exact (length_le hd K J).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))

theorem count_raw [Fintype K] (hd : 1 ≤ d) (c : Bool) (v : ℕ)
    (s : Finset (Box d c n → K))
    (h : ∀ a ∈ s, finrank K (LinearMap.range (op (expand d c n a))) ≤ v) :
    s.card ≤ width d n ^ v * Fintype.card K ^ length d n v := by
  classical
  let sets (f : Fin v → Word d n) := s.filter fun a =>
    pivots (LinearMap.range (op (expand d c n a))) ⊆ univ.image f
  have sub : s ⊆ univ.biUnion sets := by
    intro a ha
    obtain ⟨f,hf⟩ := covering ((pivot_le _).trans (h _ ha))
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨ha,hf⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin v → Word d n, Fintype.card K ^ length d n v := by
      refine sum_le_sum fun f _ => count_fixed hd c v (J:=univ.image f) ?_ _ ?_
      · exact card_image_le.trans (by simp)
      exact fun a ha => (mem_filter.mp ha).2
    _ = _ := by simp [width,Word,Index]

private theorem overhead {w r n : ℕ} (hw : 3 ≤ w) (hr : 2*r = w*(w+1)) (hn : 4 ≤ n) :
    w*n*w^n ≤ r^n := by
  have h : 2*w ≤ r := by nlinarith
  have h' : w*w ≤ 2*r := by nlinarith
  induction n, hn using Nat.le_induction with
  | base =>
    calc
      _ = (w*w)*(2*w)^3/2 := by
        symm
        exact Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) (by ring)
      _ ≤ (2*r)*r^3/2 := Nat.div_le_div_right (Nat.mul_le_mul h' (Nat.pow_le_pow_left h _))
      _ = _ := Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) (by ring)
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (w*n*w^n)*(2*w) := by
        have h₁ := Nat.mul_le_mul_left (w*(w^n)*w) (show n+1 ≤ n*2 by omega)
        nlinarith only [h₁]
      _ ≤ _ := Nat.mul_le_mul ih h

theorem pivot_overhead (hd : 1 ≤ d) (hn : 4 ≤ n) {p : ℕ} (hp : 2 ≤ p) :
    (width d n) ^ (width d n) ≤ p^((count d false)^n) := by
  have eq : 2*count d false = (d+2)*((d+2)+1) := by
    have g := double_count d false
    simp only [Bool.false_eq_true,ite_false,mul_zero,sub_zero] at g
    exact_mod_cast g
  have lo : d+2 ≤ p^(d+2) :=
    (Nat.lt_two_pow_self (n:=d+2)).le.trans (Nat.pow_le_pow_left hp _)
  calc
    _ ≤ ((p^(d+2)) ^ n) ^ (width d n) := by
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left lo _) _
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← mul_assoc]
      exact Nat.pow_le_pow_right (by omega) (overhead (by omega) eq hn)

/-- The finite-field bound with integer exponents. Taking the
word-space dimension root gives the factor 3 alpha v / n. -/
theorem low_rank [Fintype K] (hd : 1 ≤ d) (hn : 4 ≤ n) (c : Bool) (v : ℕ)
    (s : Finset (Box d c n → K))
    (h : ∀ a ∈ s, finrank K (LinearMap.range (op (expand d c n a))) ≤ v) :
    s.card ^ (width d n) ≤ Fintype.card K ^ (3*v*(count d false)^n) := by
  have hp : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have he := Nat.pow_le_pow_left (pivot_overhead hd hn hp) v
  have hc : length d n v * width d n ≤ 2*v*(count d false)^n := Nat.div_mul_le_self _ _
  refine (Nat.pow_le_pow_left (count_raw hd c v s h) (width d n)).trans ?_
  rw [mul_pow,← pow_mul, Nat.mul_comm v, pow_mul,← pow_mul (Fintype.card K)]
  refine (Nat.mul_le_mul he (Nat.pow_le_pow_right (by omega : 0 < Fintype.card K) hc)).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  ring

section Parameters
variable [CharZero K]
/-- Project coefficients of a predictor to E without changing
their action on entries already known to lie in E. -/
theorem projection (E : IntermediateField ℚ K) :
    ∃ g : K →ₗ[E] E, ∀ z ∈ E, (g z : K) = z := by
  let f : E →ₗ[E] K := Algebra.linearMap E K
  have inj : Function.Injective f := fun _ _ h => Subtype.ext h
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨g,fun z hz => congrArg Subtype.val (LinearMap.congr_fun hg ⟨z,hz⟩)⟩

omit [CharZero K] in
theorem coefficients (p : (Word d n → K) →ₗ[K] K) (u : Word d n → K) :
    p u = ∑ i, u i * p (Pi.single i 1) := by
  conv_lhs => rw [← (Pi.basisFun K (Word d n)).sum_repr u,map_sum]
  simp

theorem leading_parameter (E : IntermediateField ℚ K) {F : Array2 K d n} (hf : inSlice c F)
    {x y : Word d n} (hd : F x y ∉ E)
    (hle : ∀ i j, grade i + grade j < grade x + grade y → F i j ∈ E) :
    x ∈ pivots (LinearMap.range (op F)) ∨ y ∈ pivots (LinearMap.range (op F)) := by
  classical
  by_cases hx : x ∈ pivots (LinearMap.range (op F))
  · exact Or.inl hx
  obtain ⟨p,hp,he⟩ := predict _ _ hx
  obtain ⟨g,hg⟩ := projection E
  let a (i : Word d n) := p (Pi.single i 1)
  let b (i : Word d n) := (g (a i) : K)
  let r := ∑ i, b i • F i
  have azero (i : Word d n) (hi : ¬ grade i < grade x) : a i = 0 := by
    unfold a
    rw [← p.map_zero]
    apply he
    intro j hj
    have h : j ≠ i := by rintro rfl; contradiction
    simp [h]
  have known : r y ∈ E := by
    unfold r
    simp only [Finset.sum_apply]
    apply E.sum_mem
    intro i _
    by_cases hi : grade i < grade x
    · exact E.mul_mem (g (a i)).property (hle i y (add_lt_add_left hi _))
    simp [b,azero i hi]
  have agree (j : Word d n) (hj : grade j < grade y) : r j = F x j := by
    have eq : F x j = ∑ i, F i j * a i := (hp _ (column F j)).symm.trans (coefficients p _)
    have e := hg _ (hle x j (add_lt_add_right hj _))
    rw [eq,map_sum] at e
    refine Eq.trans ?_ (e.trans eq.symm)
    unfold r
    simp only [Finset.sum_apply]
    push_cast
    apply sum_congr rfl
    intro i _
    by_cases hi : grade i < grade x
    · let t : E := ⟨F i j,hle i j (add_lt_add hi hj)⟩
      have hh : g (F i j * a i) = t * g (a i) := g.map_smul t (a i)
      rw [hh]
      simp [b,t,mul_comm]
    simp [b,azero i hi]
  have mem : r ∈ LinearMap.range (op F) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row hf i)
  refine Or.inr (mem_filter.mpr ⟨mem_univ _,r-F x,Submodule.sub_mem _ mem (row hf x),
    fun j hj => sub_eq_zero.mpr (agree j hj),?_⟩)
  exact sub_ne_zero.mpr (fun e => hd (e ▸ known))

theorem determined (E : IntermediateField ℚ K) {F : Array2 K d n} (hf : inSlice c F)
    (h : ∀ x y, record (pivots (LinearMap.range (op F))) F x y ∈ E) :
    ∀ x y, F x y ∈ E := by
  classical
  by_contra! hn
  let D := univ.filter fun z : Word d n × Word d n => F z.1 z.2 ∉ E
  have non : D.Nonempty := by
    obtain ⟨x,y,he⟩ := hn
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨⟨x,y⟩,mem,hmin⟩ := D.exists_min_image (fun z => grade z.1 + grade z.2) non
  have hne : F x y ∉ E := (mem_filter.mp mem).2
  have hk : Keep (pivots (LinearMap.range (op F))) x y := by
    intro u v e
    have hu : F u v ∉ E := by rwa [← hf.1 x y u v e]
    apply leading_parameter E hf hu
    intro i j hij
    rw [← same_grade e] at hij
    by_contra h
    exact (not_le.mpr hij) (hmin (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact hne (by simpa [record,hk] using h x y)

end Parameters

open scoped Classical in
def values (F : Array2 K d n) : Finset K :=
  (univ.image (fun z : Word d n × Word d n => F z.1 z.2)).erase 0

theorem mem_values {F : Array2 K d n} (x y : Word d n) (h : F x y ≠ 0) :
    F x y ∈ values F := by
  classical
  exact mem_erase.mpr ⟨h,mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩⟩

open scoped Classical in
def relabel (F : Array2 K d n) (t : values F → K) (x y : Word d n) :=
  if h : F x y = 0 then 0 else t ⟨F x y,mem_values x y h⟩

theorem value_le {J : Finset (Word d n)} {F : Array2 K d n} (h : F ∈ book K J) :
    (values F).card ≤ finrank K (book K J) := by
  classical
  let L : (values F → K) →ₗ[K] book K J :=
    { toFun := fun t => ⟨relabel F t,by
        refine ⟨⟨?_,by simp⟩,fun x hx y hy => ?_⟩
        · intro x y u v e
          simp [relabel,h.1.1 x y u v e]
        simp [relabel,h.2 x hx y hy]⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext i j
        by_cases e : F i j = 0 <;> simp [relabel,e]
      map_smul' := by
        intro t a
        apply Subtype.ext
        funext i j
        by_cases e : F i j = 0 <;> simp [relabel,e] }
  have inj : Function.Injective L := by
    intro a b e
    funext z
    obtain ⟨z,hz⟩ := z
    obtain ⟨hne,hm⟩ := mem_erase.mp hz
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hm
    have eq : relabel F a x y = relabel F b x y := congrFun (congrFun (congrArg Subtype.val e) x) y
    simpa [relabel,hne] using eq
  simpa using LinearMap.finrank_le_finrank_of_injective inj

/-- The nonzero recorded values generate all slice entries. This is
a field-of-definition estimate that does not use a dimension theorem
for constructible sets. -/
theorem parameters [CharZero K] (hd : 1 ≤ d) {F : Array2 K d n} (hf : inSlice c F)
    {v : ℕ} (hv : finrank K (LinearMap.range (op F)) ≤ v) :
    ∃ S : Finset K, S.card ≤ length d n v ∧ ∀ E : IntermediateField ℚ K,
      (∀ z ∈ S, z ∈ E) → ∀ x y, F x y ∈ E := by
  let J := pivots (LinearMap.range (op F))
  refine ⟨values (record J F),?_,fun E h => determined E hf ?_⟩
  · refine (value_le (record_mem J hf)).trans ?_
    apply (Nat.le_div_iff_mul_le (by unfold width; positivity)).mpr
    exact (length_le hd K J).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ ((pivot_le _).trans hv)))
  intro x y
  by_cases e : record J F x y = 0
  · exact e.symm ▸ E.zero_mem
  exact h _ (mem_values x y e)


end IntegralSlices.Records
