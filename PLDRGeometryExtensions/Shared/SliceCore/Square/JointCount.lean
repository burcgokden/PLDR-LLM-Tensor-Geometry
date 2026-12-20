module
public import SliceCore.Windows

/-! A two-sided restricted-image estimate for tensor box slices.
Mode 0 gives the linear marginal bound. Mode 1 gives the quadratic
bound. The two input and output restrictions need not coincide. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Joint
open Finset Module Submodule RestrictedImage

def mix (s t u v : ℝ) := (psi (s*t) u + psi (s*t) v - s*(u-v)^2)/2
def bias (c : Bool) (w : ℝ) := 2*(if c then 1 else 0)/w
def excess (c : Bool) (w : ℝ) := (w+1+bias c w)/2

section Letter
variable {I : Type} [Fintype I] [LinearOrder I] [Zero I]

def adjust (a : ℝ) (Y E D : I → ℝ) (i j : I) :=
  if i=0 then a/2*(Y i-Y j+E j-E i-D i/2) else 0

def major (a : ℝ) (Y E : I → ℝ) (D : I → I → ℝ) (i j : I) :=
  (Y i+Y j+E i+E j)/2 - (1-a)/4*(D i j+D j i) +
    adjust a Y E (fun i => D i i) i j + adjust a Y E (fun i => D i i) j i

omit [Fintype I] in
theorem major_sym (a : ℝ) (Y E : I → ℝ) (D : I → I → ℝ) (i j : I) :
    major a Y E D i j = major a Y E D j i := by
  unfold major
  ring

omit [Fintype I] in
theorem major_bound {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (Y E : I → ℝ)
    (D : I → I → ℝ) (hd : ∀ i j, 0 ≤ D i j)
    (i j : I) {v : ℝ} (hne : i = 0 → j = 0 → a = 0)
    (h : 4*v ≤ 2*(Y i+Y j+E i+E j) - (D i j+D j i))
    (hi : v ≤ Y i+E j-D i i/2) (hj : v ≤ Y j+E i-D j j/2) :
    v ≤ major a Y E D i j := by
  have hn := mul_nonneg ha (add_nonneg (hd i j) (hd j i))
  have he := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb)
  unfold major adjust
  split_ifs with e f f
  · rw [hne e f]; linarith
  · linarith only [he,mul_le_mul_of_nonneg_left hi ha,mul_nonneg ha (hd i i)]
  · linarith only [he,mul_le_mul_of_nonneg_left hj ha,mul_nonneg ha (hd j j)]
  · linarith only [hn,h]

variable (a : ℝ) (Y E : I → ℝ) (D : I → I → ℝ)

theorem sum_major :
    let w := (Fintype.card I:ℝ)
    (∑ i, ∑ j, major a Y E D i j) =
      w*((∑ i, Y i)+(∑ i, E i)) - (1-a)/2*(∑ i, ∑ j, D i j) +
      a*(w*Y 0-(∑ i,Y i)+(∑ i,E i)-w*E 0-w*D 0 0/2) := by
  intro w
  have adj : (∑ i, ∑ j, adjust a Y E (fun i => D i i) i j) =
      a/2*(w*Y 0-(∑ i,Y i)+(∑ i,E i)-w*E 0-w*D 0 0/2) := by
    rw [Finset.sum_comm]
    simp [adjust,← mul_sum,sum_sub_distrib,sum_add_distrib,w]
    left; ring
  have adj' := Finset.sum_comm (f:=fun i j => adjust a Y E (fun i => D i i) j i)
    (s:=univ) (t:=univ)
  have sw := Finset.sum_comm (f:=fun i j => D j i) (s:=univ) (t:=univ)
  simp only [major,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,adj',adj,sw,
    sum_const,card_univ,nsmul_eq_mul,w]
  ring

theorem diag_major :
    (∑ i, major a Y E D i i) = (∑ i, Y i)+(∑ i, E i)
      - (1-a)/2*(∑ i, D i i) - a*D 0 0/2 := by
  have aux (i : I) : major a Y E D i i = Y i + E i - (1-a)/2*D i i -
      (if i=0 then a*D 0 0/2 else 0) := by
    by_cases h : i=0
    · subst i; simp [major,adjust]; ring
    simp [major,adjust,h]; ring
  simp [aux,sum_add_distrib,sum_sub_distrib,← mul_sum]

theorem bound_major (c : Bool) (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : a*(Fintype.card I:ℝ) = 2*(if c then 1 else 0))
    (he : 0 ≤ E 0) (hd : ∀ i j, 0 ≤ D i j) :
    let w := (Fintype.card I:ℝ)
    2*(∑ i, ∑ j, boxWeight c (major a Y E D) i j) ≤
      (w+1-a)*(∑ i,Y i)+(w+1+a)*(∑ i,E i)-(1-a)/2*(∑ i, ∑ j, D i j) := by
  intro w
  rw [RestrictedImage.count_twice _ _ (major_sym _ _ _ _),sum_major,diag_major]
  have e : major a Y E D 0 0 = Y 0+E 0-D 0 0/2 := by simp [major,adjust]; ring
  rw [e]
  have hn := mul_nonneg (sub_nonneg.mpr hb) (sum_nonneg (s:=univ) fun i _ => hd i i)
  have hz := mul_nonneg ha (hd 0 0)
  change a*w = _ at h
  unfold w at *
  cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    linarith only [hz,hn,he,congrArg (fun x => x*Y 0) h,congrArg (fun x => x*E 0) h,
      congrArg (fun x => x*D 0 0) h]

def headY (R s t k : ℝ) (u v : I → ℝ) (i : I) :=
  R*(psi (s*t) (u i) + psi (s*t) (v i) - s*(2*k*(u i-v i)-k^2))/2
def dist (R s k : ℝ) (u v : I → ℝ) (i j : I) :=
  R*s*(u i - v j - k)^2

omit [LinearOrder I] [Zero I] in
theorem sum_dist (R s k : ℝ) (u v : I → ℝ) :
    (∑ i, ∑ j, dist R s k u v i j) =
      R*s*((Fintype.card I:ℝ)*((∑ i, (u i)^2)+(∑ i, (v i)^2)) -
        2*(∑ i, u i)*(∑ i,v i)-2*k*(Fintype.card I:ℝ)*((∑ i,u i)-(∑ i,v i))+(Fintype.card I:ℝ)^2*k^2) := by
  have h (i : I) : ∑ j, (u i-v j)^2 =
      (Fintype.card I:ℝ)*(u i)^2-2*u i*(∑ j,v j)+(∑ j,(v j)^2) := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,
      sum_const,card_univ,nsmul_eq_mul]
  have step (i j : I) : (u i-v j-k)^2 = (u i-v j)^2 - 2*k*(u i-v j) + k^2 := by ring
  simp only [dist,step,← mul_sum,h,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul]
  ring

omit [LinearOrder I] [Zero I] in
theorem sum_headY (R s t k : ℝ) (u v : I → ℝ) :
    (∑ i, headY R s t k u v i) = R*((1-s*t)*((∑ i,u i)+(∑ i,v i))+
      s*t*((∑ i,(u i)^2)+(∑ i,(v i)^2))-s*(2*k*((∑ i,u i)-(∑ i,v i))-(Fintype.card I:ℝ)*k^2))/2 := by
  simp only [headY,psi,← sum_div,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

private theorem cancel_square {w r a t : ℝ} (hw : 0 < w)
    (h : w+1-a = 2*r/w) (ha : 1-a = 2*r*t/w^2)
    (R s U V T : ℝ) :
    let k := (U-V)/w
    (w+1-a)*(R*((1-s*t)*(U+V)+s*t*T-s*(2*k*(U-V)-w*k^2))/2) -
      (1-a)/2*(R*s*(w*T-2*U*V-2*k*w*(U-V)+w^2*k^2)) = 2*r*R*mix s t (U/w) (V/w) := by
  dsimp only
  rw [h,ha]
  unfold mix psi
  field_simp
  ring

theorem aggregate_mixed {R s t r : ℝ} (c : Bool)
    (hw : 3 ≤ (Fintype.card I:ℝ)) (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hr : 2*r=(Fintype.card I:ℝ)*(Fintype.card I+1)-2*(if c then 1 else 0))
    (ht : t=weight c (Fintype.card I))
    (u v E : I → ℝ) (he : 0 ≤ E 0) :
    let w := (Fintype.card I:ℝ)
    let k := ((∑ i,u i)-(∑ i,v i))/w
    let g := major (bias c w) (headY R s t k u v) E (dist R s k u v)
    (∑ i, ∑ j, boxWeight c g i j) ≤
      r*R*mix s t ((∑ i,u i)/w) ((∑ i,v i)/w) + excess c w*(∑ i,E i) := by
  intro w k g
  have hw' : 0 < w := by unfold w; linarith
  let a := bias c w
  have ha : 0 ≤ a := by unfold a bias; positivity
  have hb : a ≤ 1 := (div_le_one hw').mpr (by unfold w; split <;> linarith)
  have h : a*w = 2*(if c then 1 else 0) := div_mul_cancel₀ _ hw'.ne'
  have hr' : 0 < 2*r := by cases c <;> norm_num at hr <;> nlinarith
  have hr0 : 0 < r := by linarith
  have heq : w+1-a = 2*r/w := by rw [eq_div_iff hw'.ne']; unfold w at *; linarith
  have ht' : 1-a = 2*r*t/w^2 := by
    change t = weight c w at ht
    change 2*r = w*(w+1)-2*(if c then 1 else 0) at hr
    rw [ht,weight,← hr]
    field_simp
    linarith [congrArg (fun x => x*w) h]
  have b := bound_major a (headY R s t k u v) E (dist R s k u v) c ha hb h he
    (fun i j => by unfold dist; positivity)
  dsimp only at b
  rw [sum_headY,sum_dist] at b
  have e := cancel_square hw' heq ht' R s (∑ i,u i) (∑ i,v i)
    ((∑ i,(u i)^2)+(∑ i,(v i)^2))
  dsimp only at e
  unfold g excess
  unfold k at *
  unfold a w at *
  linarith only [b,e]

omit [Fintype I] in
theorem four_bounds {R s t k a : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (u v X Y : I → ℝ) (i j : I) (hij : i=0 → j=0 → a=0) {m : ℝ}
    (h₁ : m ≤ R*mix s t (u i) (v j) + X j + Y i)
    (h₂ : m ≤ R*mix s t (u j) (v i) + X i + Y j)
    (h₃ : m ≤ R*mix s t (u i) (v i) + X j + Y j)
    (h₄ : m ≤ R*mix s t (u j) (v j) + X i + Y i) :
    m ≤ major a (headY R s t k u v) (fun i => X i+Y i) (dist R s k u v) i j := by
  apply major_bound ha ha' _ _ _ (fun i j => by unfold dist; positivity) _ _ hij
  all_goals unfold mix at h₁ h₂ h₃ h₄; unfold headY dist; linarith only [h₁,h₂,h₃,h₄]

end Letter

open scoped BigOperators
variable {K : Type} [Field K] {d n : ℕ} {c : Bool}
abbrev Space (K : Type) [Field K] (d n : ℕ) := Submodule K (Word d n → K)

/-- Input flags are read in descending order. -/
def lastPart (X : Space K d (n+1)) (i : Index d) :=
  layer (headPart X) OrderDual.toDual i

theorem sum_last (X : Space K d (n+1)) :
    (∑ i, finrank K (lastPart X i)) = finrank K X := by
  apply split_dim _ _ OrderDual.toDual.injective
  intro v hv
  apply Subtype.ext
  funext x
  obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Index d)).surjective x
  exact congrFun (hv a) y

def restricts (F : Array2 K d n) (X W : Space K d n) : Prop :=
  ∀ v ∈ X, (fun x => ∑ y, F x y * v y) ∈ W

variable {S : Submodule K (Array2 K d (n+1))} {X W : Space K d (n+1)}

theorem restricted_tail
    (h : ∀ F ∈ S, restricts F X W) (i j a b : Index d) (e : a.val+b.val=i.val+j.val)
    (G : S) (hg : G ∈ vanish (subBlock S) {z | order z < order (i,j)}) :
    restricts (subBlock S (a,b) G) (lastPart X b) (layer (headPart W) id a) := by
  rintro v ⟨u,hu,rfl⟩
  let f := fun x => ∑ y, G.val x y * u.val y
  have eq (l : Index d) (x : Word d n) :
      f (Fin.cons l x) =
        ∑ k, ∑ y : Word d n, G.val (Fin.cons l x) (Fin.cons k y) * u.val (Fin.cons k y) := by
    unfold f
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Index d))
      (fun z => G.val (Fin.cons l x) (Fin.cons z.1 z.2) * u.val (Fin.cons z.1 z.2)) _ (by intro; rfl),
      Fintype.sum_prod_type]
  have zero (l k : Index d) (x y : Word d n) (h₁ : l.val + k.val < a.val + b.val ∨ b.val < k.val) :
      G.val (Fin.cons l x) (Fin.cons k y) * u.val (Fin.cons k y) = 0 := by
    rcases h₁ with hk|hk
    · have g := hg (l,k) (show order (l,k) < order (i,j) from
        Prod.Lex.lt_iff.mpr (Or.inl (lt_of_lt_of_eq hk e)))
      have z : G.val (Fin.cons l x) (Fin.cons k y) = 0 := congrFun (congrFun g x) y
      rw [z,zero_mul]
    have z : u.val (Fin.cons k y) = 0 := congrFun (hu k hk) y
    rw [z,mul_zero]
  refine ⟨⟨f,h _ G.property _ u.property⟩,?_,?_⟩
  · intro l hl
    change l.val < a.val at hl
    funext x
    change f (Fin.cons l x) = 0
    rw [eq]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => zero l k x y (by omega)
  funext x
  change f (Fin.cons a x) = _
  rw [eq,Finset.sum_eq_single b]
  · rfl
  · intro k _ hne
    have hk : k.val ≠ b.val := fun he => hne (Fin.ext he)
    exact Finset.sum_eq_zero fun y _ => zero a k x y (by omega)
  · simp

theorem both_heads (hs : ∀ F ∈ S, inSlice c F)
    (h : ∀ F ∈ S, restricts F X W) (i j : Index d)
    (F : Array2 K d n) (hf : F ∈ layer (subBlock S) order (i,j)) :
    restricts F (lastPart X j) (layer (headPart W) id i) ∧
    restricts F (lastPart X i) (layer (headPart W) id j) := by
  obtain ⟨G,hg,rfl⟩ := hf
  refine ⟨restricted_tail h i j i j rfl G hg,?_⟩
  rw [swap_head hs]
  exact restricted_tail h i j j i (Nat.add_comm _ _) G hg


def portion (W : Space K d n) := (finrank K W:ℝ) / ((d+2:ℕ):ℝ)^n

def charge (c : Bool) (s : ℝ) (W : Space K d n) :=
  (s+1)/2 * (excess c (d+2:ℕ))^n * (((d+2:ℕ):ℝ)^n - (finrank K W:ℝ))

theorem codim (X : Space K d n) :
    ((d+2:ℕ):ℝ)^n - (finrank K X:ℝ) = finrank K ((Word d n → K) ⧸ X) := by
  rw [sub_eq_iff_eq_add]
  have ht : finrank K (Word d n → K) = (d+2)^n := by
    simp [Word,Index]
  exact_mod_cast ht.symm.trans X.finrank_quotient_add_finrank.symm

theorem charge_nonneg (c : Bool) {s : ℝ} (hs : 0 ≤ s) (X : Space K d n) :
    0 ≤ charge c s X := by
  rw [charge,codim]
  unfold excess bias
  positivity

theorem charge_split (c : Bool) (s : ℝ) (X : Space K d (n+1)) :
    charge c s X = excess c (d+2:ℕ) * (∑ i, charge c s (lastPart X i)) := by
  have e : (Fintype.card (Index d) : ℝ) = ((d+2:ℕ):ℝ) := by simp [Index]
  simp only [charge,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,
    sum_last,pow_succ,e]
  ring

theorem portion_split (U : Space K d (n+1)) :
    portion U = (∑ i, portion (layer (headPart U) id i)) / ((d+2:ℕ):ℝ) := by
  unfold portion
  rw [← sum_div,← Nat.cast_sum,dim_heads,div_div,pow_succ]

theorem small (U : Space K d 0) : finrank K U ≤ 1 := by
  simpa [Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using U.finrank_le

theorem small_bound (S : Submodule K (Array2 K d 0)) (X U : Space K d 0)
    (hs : finrank K S ≤ 1) (h : ∀ F ∈ S, restricts F X U) :
    finrank K S + finrank K X ≤ finrank K U + 1 := by
  have hx := small X
  by_cases h₁ : finrank K X = 0
  · omega
  by_cases h₂ : finrank K U = 0
  · have bot : U = ⊥ := Submodule.finrank_eq_zero.mp h₂
    have top : X = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa [Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using
        (show finrank K X = 1 by omega)
    have hz : S = ⊥ := by
      apply eq_bot_iff.mpr
      intro F hF
      funext x y
      have e := h F hF (Pi.single y 1) (by rw [top]; trivial)
      rw [bot,Submodule.mem_bot] at e
      have ex := congrFun e x
      change (∑ z, F x z * (Pi.single y (1:K) : Word d 0 → K) z) = 0 at ex
      rw [Finset.sum_eq_single y] at ex
      · simpa using ex
      · intro z _ hz
        simp [hz]
      · exact fun h => (h (mem_univ _)).elim
    rw [hz,finrank_bot]
    omega
  omega

theorem mix_empty {m x y u v : ℕ} {s t : ℝ}
    (hm : m ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (ha : m+x ≤ u+1) (hb : m+y ≤ v+1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (m:ℝ) ≤ mix s t u v + (s+1)/2*(1-x) + (s+1)/2*(1-y) := by
  have lin : 2*(m:ℝ)+x+y ≤ (u:ℝ)+v+2 := by
    exact_mod_cast (show 2*m+x+y ≤ u+v+2 by omega)
  have quad : (m:ℝ)+x+y ≤ (u:ℝ)*v+2 := by
    have hg : m+x+y ≤ u*v+2 := by
      by_cases h : m+x+y ≤ 2
      · omega
      rw [show u = 1 by omega,show v = 1 by omega]
      omega
    exact_mod_cast hg
  have gap (i : ℕ) (hi : i ≤ 1) : (i:ℝ)^2 = (i:ℝ) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> norm_num
  unfold mix psi
  rw [gap u hu,gap v hv]
  linarith only [mul_le_mul_of_nonneg_left lin (sub_nonneg.mpr hs'),mul_le_mul_of_nonneg_left quad hs,
    congrArg (fun x : ℝ => s*x) (gap u hu),congrArg (fun x : ℝ => s*x) (gap v hv)]

set_option maxHeartbeats 1100000 in
/-- Two simultaneous domain and range restrictions. The two end
points of the interpolation yield the two joint-image estimates. -/
theorem mixed_count (hd : 1 ≤ d) (c : Bool) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (n : ℕ) (S : Submodule K (Array2 K d n)) (X U Y V : Space K d n)
    (hS : ∀ F ∈ S, inSlice c F) (h₁ : ∀ F ∈ S, restricts F X U) (h₂ : ∀ F ∈ S, restricts F Y V) :
    (finrank K S:ℝ) ≤ (count d c:ℝ)^n * mix s (weight c (d+2:ℕ)) (portion U) (portion V)
      + charge c s X + charge c s Y := by
  induction n with
  | zero =>
    have hm : finrank K S ≤ 1 := by
      simpa [Array2,Word,Index,Module.finrank_pi_fintype,Fintype.card_fun] using S.finrank_le
    simpa only [portion,charge,pow_zero,div_one,mul_one,one_mul] using
      mix_empty (t:=weight c (d+2:ℕ)) hm (small X) (small Y) (small U) (small V)
        (small_bound S X U hm h₁) (small_bound S Y V hm h₂) hs hs'
  | succ n ih =>
    let w : ℝ := (d+2:ℕ)
    let r : ℝ := count d c
    let t := weight c w
    let u (i : Index d) := portion (layer (headPart U) id i)
    let v (i : Index d) := portion (layer (headPart V) id i)
    let P (i : Index d) := charge c s (lastPart X i)
    let Q (i : Index d) := charge c s (lastPart Y i)
    let E (i : Index d) := P i + Q i
    let k := ((∑ i, u i)-(∑ i, v i))/w
    let g := major (bias c w) (headY (r^n) s t k u v) E (dist (r^n) s k u v)
    have ew : 3 ≤ w := by unfold w; exact_mod_cast (show 3 ≤ d+2 by omega)
    have cw : (Fintype.card (Index d) : ℝ) = w := by simp [Index,w]
    have hw : 0 < w := by linarith
    have hR : 0 ≤ r^n := by unfold r; positivity
    have ha : 0 ≤ bias c w := by unfold bias; positivity
    have hb : bias c w ≤ 1 := (div_le_one hw).mpr (by split <;> linarith)
    have key (i j : Index d) :
        (finrank K (layer (subBlock S) order (i,j)):ℝ) ≤ boxWeight c g i j := by
      unfold boxWeight
      split
      · rename_i hij
        have h : i=0 → j=0 → bias c w=0 := by
          intro ei ej
          cases c
          · simp [bias]
          exact (hij.2 ⟨rfl,ei,ej⟩).elim
        have hX := both_heads hS h₁ i j
        have hY := both_heads hS h₂ i j
        apply four_bounds (k:=k) (t:=t) hR hs ha hb u v P Q i j h
        · exact ih _ _ _ _ _ (tail_slice hS i j) (fun F hf => (hX F hf).1) (fun F hf => (hY F hf).2)
        · exact ih _ _ _ _ _ (tail_slice hS i j) (fun F hf => (hX F hf).2) (fun F hf => (hY F hf).1)
        · exact ih _ _ _ _ _ (tail_slice hS i j) (fun F hf => (hX F hf).1) (fun F hf => (hY F hf).1)
        · exact ih _ _ _ _ _ (tail_slice hS i j) (fun F hf => (hX F hf).2) (fun F hf => (hY F hf).2)
      · rename_i h
        rw [diag_layer hS i j h,finrank_bot]
        simp
    have he : 0 ≤ E 0 := add_nonneg (charge_nonneg c hs _) (charge_nonneg c hs _)
    have h := aggregate_mixed (r:=r) (t:=t) c (by rw [cw]; exact ew) hR hs
      (by rw [cw]; exact double_count d c) (by rw [cw]) u v E he
    rw [cw] at h
    have b : (finrank K S:ℝ) ≤ ∑ i, ∑ j, boxWeight c g i j := by
      rw [← dim_blocks S,Fintype.sum_prod_type]
      simp only [Nat.cast_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => key i j
    refine (b.trans h).trans_eq ?_
    rw [portion_split U,portion_split V,charge_split c s X,charge_split c s Y,pow_succ]
    unfold E P Q u v w r t
    rw [sum_add_distrib]
    ring

def beta (d : ℕ) (c : Bool) (n : ℕ) :=
  (2*(count d false:ℝ) / (count d c:ℝ) - 1)^n

def loss (X : Space K d n) := (finrank K ((Word d n → K) ⧸ X):ℝ) / ((d+2:ℕ):ℝ)^n

theorem normalize_charge (c : Bool) (s : ℝ) (X : Space K d n) :
    charge c s X = (count d c:ℝ)^n * ((s+1)/2 * beta d c n * loss X) := by
  let w : ℝ := (d+2:ℕ)
  let r : ℝ := count d c
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; exact_mod_cast positive d c
  have e : excess c w = r*(2*(count d false:ℝ)/r-1)/w := by
    have h : 2*r=w*(w+1)-2*(if c then 1 else 0) := double_count d c
    have h' : 2*(count d false:ℝ)=w*(w+1) := by simpa [w] using double_count d false
    rw [eq_div_iff hw.ne',mul_sub,← mul_div_assoc,mul_comm r, mul_div_cancel_right₀ _ hr.ne']
    unfold excess bias
    field_simp
    linarith
  unfold w r at e
  rw [charge,codim,e,div_pow,mul_pow]
  unfold beta loss
  ring

/-- Both joint-image bounds with the exact beta from the square criterion.
X can be the inverse image of the joint image of the remaining members
under one block. Its codimension then equals the marginal rank increment. -/
theorem joint_bounds (hd : 1 ≤ d) (c : Bool) (n : ℕ)
    (S : Submodule K (Array2 K d n)) (X U : Space K d n)
    (hS : ∀ F ∈ S, inSlice c F) (h : ∀ F ∈ S, restricts F X U) :
    (finrank K S:ℝ) / (count d c:ℝ)^n ≤ portion U + beta d c n * loss X ∧
    (finrank K S:ℝ) / (count d c:ℝ)^n ≤ psi (weight c (d+2:ℕ)) (portion U) +
      2 * beta d c n * loss X := by
  have hp : 0 < (count d c:ℝ) := by exact_mod_cast positive d c
  have p := mixed_count hd c 0 le_rfl zero_le_one n S X U X U hS h h
  have q := mixed_count hd c 1 zero_le_one le_rfl n S X U X U hS h h
  rw [normalize_charge] at p q
  unfold mix psi at p q
  constructor
  · apply (div_le_iff₀ (pow_pos hp _)).mpr
    linarith only [p]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  unfold psi
  linarith only [q]


end IntegralSlices.Joint
