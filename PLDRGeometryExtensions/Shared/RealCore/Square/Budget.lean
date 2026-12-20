module
public import RealCore.Square.Parameters

/-! Turning the square margin into a count of field generators. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.RealBounds
open Finset Module Submodule RestrictedImage Joint CeilingProof CeilingProof.Square

def expense (R P u v h : ℝ) := min (3*P*(v/u)) (R-h)

private theorem margin_identity {u R : ℝ} (hu : 0 < u) (hr : 0 < R)
    (P v h L τ t w : ℝ) :
    let D := 6*L/(u^2/R) * min (3*(P/R)*(v/u)) (1-h/R)
    u^2*margin τ (t/u) (w/u) (h/R) D =
      u^2/R*(R-h)-6*L*expense R P u v h-t*(2*u-t-(1-τ/8)*w) := by
  have e : min (3*(P/R)*(v/u)) (1-h/R) = expense R P u v h / R := by
    unfold expense
    rw [← min_div_div_right hr.le]
    congr 1
    · ring
    field_simp
  dsimp only
  unfold margin
  rw [e]
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem budget {u R P v h L τ t w z B m gap : ℝ}
    (hu : 0 < u) (hr : 0 < R) (hp : R ≤ P) (hv : 0 ≤ v)
    (hh : h ≤ R) (hL : 1 ≤ L) (ht : 1 ≤ t) (hw : 1 ≤ w) (hz : 0 ≤ z)
    (he : t+w ≤ u) (hxz : v+(L-1)*z ≤ w) (hlz : L*z ≤ w)
    (htau : 3/10 ≤ τ) (htau' : τ ≤ 1)
    (hm : u*u ≤ m*R) (hg : gap ≤ τ^2*u/8)
    (htest : 1512*(P/R)*B ≤ (u^2/R)*τ^4)
    (hl : L*τ^2 ≤ 14*B) (hl' : 12*B ≤ (L-1)*τ^2)
    (h₁ : h/R ≤ psi τ (1-t/u)) (h₂ : h/R ≤ w/u+B*(z/u))
    (h₃ : h/R ≤ psi τ (w/u) + 2*B*(z/u)) :
    6*L*expense R P u v h + t*(2*u-t-(1-τ/8)*w) + gap ≤ m*(R-h) := by
  have pos : 0 < τ := by linarith
  have ap : 1 ≤ P/R := (one_le_div hr).mpr hp
  have cp : 0 < u^2/R := by positivity
  have tu : 1 ≤ u*(t/u) := by rw [mul_div_cancel₀ _ hu.ne']; exact ht
  have wu : 1 ≤ u*(w/u) := by rw [mul_div_cancel₀ _ hu.ne']; exact hw
  have gu : w/u ≤ 1-t/u := by
    rw [le_sub_iff_add_le,← add_div,div_le_one hu]
    linarith
  have xz : v/u+(L-1)*(z/u) ≤ w/u := by
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right hxz hu.le
  have lz : L*(z/u) ≤ w/u := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlz hu.le
  let D := 6*L/(u^2/R) * min (3*(P/R)*(v/u)) (1-h/R)
  have b := square_margin (D:=D) pos htau' hu.le (by positivity) tu (by positivity) wu gu
    (by positivity) (by positivity) (by linarith) ap cp htest hl hl' xz lz h₁ h₂ h₃ rfl
  have e := margin_identity hu hr P v h L τ t w
  dsimp only at e
  unfold D at b
  rw [e] at b
  have p : u^2/R ≤ m := (div_le_iff₀ hr).mpr (by nlinarith)
  linarith only [hg,b,mul_le_mul_of_nonneg_right p (sub_nonneg.mpr hh)]

def samples (d n : ℕ) (c : Bool) :=
  ⌈1 + 12*beta d c n / (weight c (d+2:ℕ))^2⌉₊

theorem scales {d n : ℕ} (hd : 1 ≤ d) (c : Bool)
    (h : 1512 ≤ eta c (d+2:ℕ) ^ n * weight c (d+2:ℕ) ^ 4) :
    let u : ℝ := (d+2:ℕ)
    let R : ℝ := (count d c:ℝ)^n
    let P : ℝ := (count d false:ℝ)^n
    let τ := weight c u
    let B := beta d c n
    let L : ℝ := samples d n c
    3/10 ≤ τ ∧ τ ≤ 1 ∧ 1 ≤ L ∧ R ≤ P ∧
    1512*(P/R)*B ≤ ((u^n)^2/R)*τ^4 ∧ L*τ^2 ≤ 14*B ∧ 12*B ≤ (L-1)*τ^2 := by
  intro u R P τ B L
  have hw : 3 ≤ u := by unfold u; exact_mod_cast (show 3 ≤ d+2 by omega)
  have ht : 3/10 ≤ τ := (ratio_small hw c).2
  have ht' : τ ≤ 1 := (weight_range hw c).2
  have hp : 0 < τ := by linarith
  have hr : 0 < (count d c:ℝ) := by exact_mod_cast positive d c
  have hl : (count d c:ℝ) ≤ (count d false:ℝ) := by
    exact_mod_cast (show count d c ≤ count d false by unfold count; simp)
  have hb : 1 ≤ B := one_le_pow₀ (show (1:ℝ) ≤ 2*count d false/(count d c:ℝ)-1 by
    rw [le_sub_iff_add_le,le_div_iff₀ hr]; linarith)
  have hs := sample_length hp ht' hb
  have hv : 0 ≤ 12*B/τ^2 := by positivity
  have hL : 1 ≤ L := (le_add_of_nonneg_right hv).trans (Nat.le_ceil _)
  refine ⟨ht,ht',hL,pow_le_pow_left₀ hr.le hl _,?_,hs.2,hs.1⟩
  have hh := size_in_counts hd c h
  dsimp only at hh
  rw [div_pow,div_pow,← pow_mul,Nat.mul_comm 2,pow_mul] at hh
  exact hh

abbrev size (d n : ℕ) := (d+2)^n
def limit (d n : ℕ) (c : Bool) (v h : ℕ) :=
  expense (measured d n c) (measured d n false) (size d n) v h
def threshold (d : ℕ) (c : Bool) := 1-weight c (d+2:ℕ)/8

def Budget (d n : ℕ) (c : Bool) (t h v w : ℕ) : Prop :=
  6*(samples d n c:ℝ)*limit d n c v h +
    (t:ℝ)*(2*(size d n:ℝ)-t-threshold d c*w) + ((size d n/100:ℕ):ℝ) ≤
    (ceiling d c n:ℝ)*((measured d n c:ℝ)-h)

variable {K : Type} [Field K] {d n q : ℕ} {c : Bool}
  {Z : (Word d n → K) →ₗ[K] (Fin q → K)}

theorem dimension_sum (c : Bool) (Z : (Word d n → K) →ₗ[K] (Fin q → K)) :
    finrank K (LinearMap.range (push c Z)) + finrank K (Kernel c Z) = measured d n c := by
  rw [Kernel,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]
  simp only [Box,Fintype.card_fun,slots,Fintype.card_fin,count,measured]

theorem word_dim (K : Type) [Field K] (d n : ℕ) :
    finrank K (Word d n → K) = size d n := by simp [Word,Index,size]

theorem rank_pos {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    {f : A →ₗ[K] B} (h : f ≠ 0) : 1 ≤ finrank K (LinearMap.range f) := by
  by_contra! hz
  exact h (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))

theorem witness_rank (hk : Kernel c Z ≠ ⊥) :
    ∃ f : Kernel c Z, 1 ≤ finrank K (LinearMap.range (Joint.action c Z f)) := by
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let f : Kernel c Z := ⟨v,hv⟩
  refine ⟨f,rank_pos ?_⟩
  intro h
  apply ne
  apply faithful d c n
  rw [map_zero]
  have he : Matrix.toLin' (Matrix.of (expand d c n v)) = 0 := h
  have hm := Matrix.toLin'.injective (he.trans (map_zero Matrix.toLin').symm)
  exact congrArg Matrix.of.symm hm

theorem top_rank (hk : Kernel c Z ≠ ⊥) {L : Type} [Fintype L] [DecidableEq L]
    {a : L → Kernel c Z} {i : L} {z : ℕ} (p : Profile c Z a i z) :
    let v := finrank K (LinearMap.range (Joint.action c Z (a i)))
    1 ≤ v ∧ ∀ f : Kernel c Z, finrank K (LinearMap.range (Joint.action c Z f)) ≤ v := by
  intro v
  have bound (f : Kernel c Z) : finrank K (LinearMap.range (Joint.action c Z f)) ≤ v := by
    have e := p.maximum (fun _ => f) {i}
    unfold dimAt spanAt joint at e
    rw [sup_singleton,sup_singleton] at e
    exact e
  obtain ⟨f,hf⟩ := witness_rank hk
  exact ⟨hf.trans (bound f),bound⟩

set_option maxHeartbeats 1100000 in
theorem profile_budget (hd : 1 ≤ d)
    (test : 1512 ≤ eta c (d+2:ℕ) ^ n * weight c (d+2:ℕ) ^ 4)
    (hz : Z ≠ 0) (hk : Kernel c Z ≠ ⊥)
    {a : Fin (samples d n c) → Kernel c Z} {i : Fin (samples d n c)} {z : ℕ}
    (p : Profile c Z a i z) :
    Budget d n c (finrank K (LinearMap.range Z)) (finrank K (Kernel c Z))
      (finrank K (LinearMap.range (Joint.action c Z (a i)))) (dimAt c Z a univ) := by
  let u := size d n
  let R := measured d n c
  let P := measured d n false
  let L := samples d n c
  let t := finrank K (LinearMap.range Z)
  let v := finrank K (LinearMap.range (Joint.action c Z (a i)))
  let w := dimAt c Z a univ
  let h := finrank K (Kernel c Z)
  let τ := weight c (d+2:ℕ)
  let B := beta d c n
  obtain ⟨ht,ht',hL,hr,hh,h₁,h₂⟩ := scales hd c test
  have hp : 1 ≤ t := rank_pos hz
  have hl : 1 ≤ L := by exact_mod_cast hL
  have hv : 1 ≤ v := (top_rank hk p).1
  have first : v+(L-1)*z ≤ w := by simpa only [Fintype.card_fin] using p.first (a i)
  have all : L*z ≤ w := by simpa only [Fintype.card_fin] using p.total
  have wh : 1 ≤ w := by omega
  have rank : t+finrank K (LinearMap.ker Z) = u :=
    Z.finrank_range_add_finrank_ker.trans (word_dim K d n)
  have hw : w ≤ finrank K (LinearMap.ker Z) := Submodule.finrank_mono p.contained
  have hu : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hrp : 0 < (R:ℝ) := by exact_mod_cast Nat.pow_pos (positive d c) (n:=n)
  have hR : h ≤ R := (Nat.le_add_left _ _).trans_eq (dimension_sum c Z)
  have ker : (finrank K (LinearMap.ker Z):ℝ)/u = 1-(t:ℝ)/u := by
    have e : (t:ℝ)+finrank K (LinearMap.ker Z) = u := by exact_mod_cast rank
    field_simp
    linarith
  have f : fraction c Z = (h:ℝ)/R := by simp only [fraction,h,R,measured,Nat.cast_pow]
  have g : portion (spanAt c Z a univ) = (w:ℝ)/u := by
    simp only [portion,w,dimAt,u,size,Nat.cast_pow]
  have l : portion (LinearMap.ker Z) = 1-(t:ℝ)/u := by
    rw [← ker]
    simp only [portion,u,size,Nat.cast_pow]
  have p₁ := p.global
  have p₂ := p.linear
  have p₃ := p.quadratic
  rw [f,l] at p₁
  rw [f,g,← Nat.cast_pow] at p₂ p₃
  have big : 1512*((P:ℝ)/R)*B ≤ ((u:ℝ)^2/R)*τ^4 := by
    simpa only [P,R,measured,u,size,Nat.cast_pow] using hh
  have rule : (R:ℝ) ≤ P := by simpa only [R,P,measured,Nat.cast_pow] using hr
  have m : (u:ℝ)*u ≤ (ceiling d c n:ℝ)*R := by
    exact_mod_cast (ceiling_le d n _ c).mp le_rfl
  have ex : (v:ℝ)+((L:ℝ)-1)*z ≤ w := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_one] using
      (Nat.cast_le.mpr first : ((v+(L-1)*z:ℕ):ℝ) ≤ w)
  exact budget hu hrp rule (Nat.cast_nonneg v) (by exact_mod_cast hR) hL (by exact_mod_cast hp)
    (by exact_mod_cast wh) (Nat.cast_nonneg z) (by exact_mod_cast (show t+w ≤ u by omega))
    ex (by exact_mod_cast all) ht ht' m (exponent_minimum (u:=u) ht) big h₁ h₂ p₁ p₂ p₃

theorem large_words (hd : 1 ≤ d) (hn : 12 ≤ n) : 3^12 ≤ size d n :=
  (Nat.pow_le_pow_left (by omega : 3 ≤ d+2) _).trans (Nat.pow_le_pow_right (by omega) hn)

theorem count_cost {v h : ℕ} (hh : h ≤ measured d n c) :
    (cost d n c v h:ℝ) ≤ limit d n c v h := by
  have hu : 0 < (size d n:ℝ) := by unfold size; positivity
  have e : (Records.length d n v:ℝ)*size d n ≤ 2*v*(measured d n false:ℝ) := by
    exact_mod_cast (show Records.length d n v * size d n ≤ 2*v*measured d n false
      from Nat.div_mul_le_self _ _)
  unfold cost limit expense
  rw [Nat.cast_min,Nat.cast_sub hh]
  apply min_le_min _ le_rfl
  rw [← mul_div_assoc,le_div_iff₀ hu]
  nlinarith only [e,show 0 ≤ (v:ℝ)*measured d n false by positivity]

theorem natural_budget {t h v w k r : ℕ} (hd : 1 ≤ d) (hn : 12 ≤ n) (hc : k+w = size d n)
    (ht : t ≤ k) (hr : r+h = measured d n c) (hb : Budget d n c t h v w) :
    samples d n c * cost d n c v h + t*(size d n + (k-t)) + 2 ≤ ceiling d c n * r := by
  have hg : 2 ≤ size d n / 100 := by
    have e := large_words hd hn
    omega
  have hge : (2:ℝ) ≤ ((size d n / 100:ℕ):ℝ) := by exact_mod_cast hg
  have hh : h ≤ measured d n c := by omega
  have a := count_cost (v:=v) hh
  have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (samples d n c))
  have e : (r:ℝ)+h = measured d n c := by exact_mod_cast hr
  have kw : (k:ℝ)+w = size d n := by exact_mod_cast hc
  have htau : threshold d c ≤ 1 := sub_le_self _ (div_nonneg
    (weight_range (show (3:ℝ) ≤ ((d+2:ℕ):ℝ) by exact_mod_cast (show 3 ≤ d+2 by omega)) c).1
    (by norm_num))
  have wle : (t:ℝ) * (size d n + ((k:ℝ)-t)) ≤ t * (2*(size d n:ℝ)-t-threshold d c*w) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [kw,mul_le_mul_of_nonneg_right htau (Nat.cast_nonneg (α:=ℝ) w)]
  have out : (samples d n c:ℝ)*cost d n c v h + (t:ℝ)*(size d n + ((k:ℝ)-t)) + 2 ≤
      (ceiling d c n:ℝ)*r := by
    unfold Budget at hb
    rw [show (measured d n c:ℝ)-h = r by linarith] at hb
    have pos : 0 ≤ (samples d n c:ℝ)*cost d n c v h := by positivity
    linarith only [hb,pos,b,wle,hge]
  have e' : (((k-t:ℕ):ℝ)) = (k:ℝ)-t := Nat.cast_sub ht
  rw [← e'] at out
  exact_mod_cast out

set_option maxHeartbeats 800000 in
/-- The positive-kernel parameter bound needed to exclude all bad
points of a generic line. Algebraic closure is unnecessary here. -/
theorem positive_incidence [CharZero K] (hd : 1 ≤ d) (hn : 12 ≤ n)
    (test : 1512 ≤ eta c (d+2:ℕ) ^ n * weight c (d+2:ℕ) ^ 4) :
    PositiveIncidence (K:=K) d n c := by
  classical
  intro Z hz hk
  have ne : Z ≠ 0 := by
    obtain ⟨i,j,h⟩ := hz
    intro e
    simp [e] at h
  have npos : 0 < samples d n c := by
    have e := (scales hd c test).2.2.1
    exact Nat.succ_le_iff.mp (by exact_mod_cast e)
  let : Nonempty (Fin (samples d n c)) := ⟨⟨0,npos⟩⟩
  obtain ⟨a,i,z,p⟩ := profile (I:=Fin (samples d n c)) c Z hd
  have b := profile_budget hd test ne hk p
  let U := spanAt c Z a univ
  let v := finrank K (LinearMap.range (Joint.action c Z (a i)))
  obtain ⟨S,hs,hS⟩ := description c Z hd a v (top_rank hk p).2
  rw [Fintype.card_fin] at hs
  have hu : finrank K ((Word d n → K) ⧸ U) + dimAt c Z a univ = size d n :=
    U.finrank_quotient_add_finrank.trans (word_dim K d n)
  have ht : finrank K (LinearMap.range Z) ≤ finrank K ((Word d n → K) ⧸ U) := by
    have rank := Z.finrank_range_add_finrank_ker.trans (word_dim K d n)
    have hw : dimAt c Z a univ ≤ finrank K (LinearMap.ker Z) :=
      Submodule.finrank_mono p.contained
    omega
  have bound := natural_budget hd hn hu ht (dimension_sum c Z) b
  exact ⟨S,(Nat.add_le_add_right hs 2).trans bound,hS⟩


open Incidence Matrix

section Specialization
variable {O I J Q : Type} [Fintype O] [Fintype I] [Fintype J] [Fintype Q]
  [DecidableEq I] [DecidableEq Q]
abbrev Input (O I J Q : Type) := (J × Q × I) ⊕ ((J × O) × Q × I)

def minor {R : Type} [CommRing R] (V : Slice O I) (x : Input O I J Q → R) :=
  (build V (fun j q i => x (.inl (j,q,i))) *
    Matrix.of (fun y z => x (.inr (y,z)))).det

theorem minor_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (V : Slice O I) (x : Input O I J Q → R) :
    f (minor V x) = minor V (f ∘ x) := by
  unfold minor
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,build_map]
  rfl

theorem integral_minor (V : Slice O I) (a : J → Q → I → K)
    (h : Function.Surjective (build V a).mulVec) :
    ∃ (A : J → Q → I → ℤ) (Y : Matrix (J × O) (Q × I) ℤ), (system V A * Y).det ≠ 0 := by
  obtain ⟨Y,hY⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let x : Input O I J Q → K :=
    Sum.elim (fun z => a z.1 z.2.1 z.2.2) (fun z => Y z.1 z.2)
  have hx : minor V x ≠ 0 := by
    change (build V a * Y).det ≠ 0
    rw [hY,det_one]
    exact one_ne_zero
  let P := minor V (MvPolynomial.X (R:=ℤ) (σ:=Input O I J Q))
  have hp : P ≠ 0 := by
    intro e
    have g := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom K) x) e
    unfold P at g
    rw [minor_map,map_zero] at g
    exact hx (by simpa only [Function.comp_def,MvPolynomial.eval₂Hom_X'] using g)
  obtain ⟨u,hu⟩ : ∃ u, MvPolynomial.eval u P ≠ 0 := by
    by_contra! e
    exact hp (MvPolynomial.funext (fun z => by rw [map_zero,e]))
  unfold P at hu
  rw [minor_map] at hu
  simp only [Function.comp_def,MvPolynomial.eval_X,minor,build_int] at hu
  exact ⟨fun j q i => u (.inl (j,q,i)),Matrix.of (fun y z => u (.inr (y,z))),hu⟩
end Specialization

/-- A compression with nonzero integer determinant, sufficient for a
rational right inverse, at the ceiling throughout the square range. -/
theorem square_minor (hd : 1 ≤ d) (hn : 12 ≤ n)
    (test : 1512 ≤ eta c (d+2:ℕ) ^ n * weight c (d+2:ℕ) ^ 4) :
    ∃ (A : Fin (ceiling d c n) → Fin ((d+2)^n) → Word d n → ℤ)
      (Y : Matrix (Fin (ceiling d c n) × Box d c n) (Fin ((d+2)^n) × Word d n) ℤ),
      (system (words (block d c) n) A * Y).det ≠ 0 := by
  obtain ⟨L,field,zero,closed,a,ha⟩ := generic_field (Axis d n ((d+2)^n) (ceiling d c n))
  have onto := onto_generic hd (by omega : 1 ≤ n) (positive_incidence (K:=L) hd hn test) ha 0 0
  exact integral_minor _ _ (onto_build c _ onto)


end IntegralSlices.RealBounds
