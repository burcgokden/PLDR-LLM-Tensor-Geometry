module
public import Proofs.Attainment
public import Proofs.Grid

/- The correction exponent is immaterial when corrections vanish.
   For integral sites the source denominator limits the effective grid. -/
@[expose] public section
noncomputable section
open Matrix Finset IntegralSlices
namespace PLGADistortion
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {d N m a b : ℕ} {c ints noG : Bool}

/-- Apply the finite estimate to the same minimizer at arbitrarily large exponents. -/
theorem no_correction_lower (hd : 1 ≤ d) :
    ideal d N m c ≤ distortion T d N m a b c ints true := by
  let x := distortion T d N m a b c ints true
  have hx : x ∈ lossSet T d N m a b c ints true := distortion_mem_lossSet hd
  obtain ⟨Z,H,D,E,hD,hz,hh,he,heq⟩ := hx
  have hzero := hh rfl
  subst H
  have stable (k : ℕ) : x ∈ lossSet T d N m k b c ints true :=
    ⟨Z,0,D,E,hD,hz,hh,by simpa [castZ] using he,heq⟩
  change ideal d N m c ≤ x
  by_contra! h
  have gap := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(b:ℝ)/(ideal d N m c - x))
  have hk' : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hl := finite_lower (Nat.cast_pos.mp hk') (stable k)
  have small : 2*(b:ℝ)/k < ideal d N m c - x := by
    rw [div_lt_iff₀ hk', mul_comm (ideal d N m c - x)]
    exact (div_lt_iff₀ gap).mp hk
  linarith

def denominator (d : ℕ) (c : Bool) : ℕ := 2 * (if c then d+2 else 1)

lemma polar_scaled (p q : Cell d) :
    ∃ z : ℤ, (z:ℝ) = denominator d c * ((polar d c p q : ℚ) : ℝ) := by
  let entry (i j : Index d) : ℤ :=
    (if i = j then (if c then (d:ℤ)+2 else 1) else 0) - (if c then 1 else 0)
  refine ⟨(if p.1 = q.1 then entry p.2 q.2 else 0) +
          (if p.2 = q.1 then entry p.1 q.2 else 0), ?_⟩
  cases c <;> simp [polar,entry,denominator] <;> split_ifs <;> push_cast <;> field_simp <;> ring

omit [Nonempty T] in
lemma image_scaled {D : Out T (W d N) ℝ} (h : imageOf d N m c true D) :
    ∃ Z : Out T (W d N) ℤ, castZ Z = (denominator d c : ℝ)^N • D := by
  obtain ⟨A,B,L,hA,hB,hL,rfl⟩ := h
  obtain ⟨V,rfl⟩ := hB rfl
  choose U hu using fun j => hA j rfl
  choose W' hw using fun j => hL j rfl
  choose z hz using polar_scaled (d:=d) (c:=c)
  let X : Matrix (W d N × W d N) (O d N) ℤ :=
    Matrix.of fun p q => ∏ i, z (p.1 i,p.2 i) (q i)
  have hx : castZ (token T X) = (denominator d c : ℝ)^N • source T d N c := by
    ext ⟨⟨t,x⟩,⟨u,y⟩⟩ a
    by_cases htu : t = u <;>
      simp [X,castZ,token,source,powerMat,htu,hz,prod_mul_distrib]
  refine ⟨∑ j, kronecker (U j) V * token T X * W' j, ?_⟩
  have castsum {I J : Type} (F : Fin m → Matrix I J ℤ) :
      castZ (∑ j, F j) = ∑ j, castZ (F j) := by
    ext
    simp [castZ,Matrix.sum_apply]
  rw [castsum, Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  have hk : castZ (kronecker (U j) V) = kronecker (castZ (U j)) (castZ V) := by
    ext ⟨_,_⟩ ⟨_,_⟩
    simp [castZ]
  rw [hu,hw,← Matrix.smul_mul,← Matrix.mul_smul,← hx,← hk]
  exact (Matrix.map_mul.trans (congrArg (· * castZ (W' j)) Matrix.map_mul))

lemma grid_gcd (b q N : ℕ) (hq : q ≠ 0) :
    Nat.gcd (2^b) (q^N) = 2^min b (N * q.factorization 2) := by
  apply Nat.factorization_inj (by exact Nat.gcd_ne_zero_left (by positivity)) (by exact pow_ne_zero _ (by decide))
  rw [Nat.factorization_gcd (by positivity) (by positivity)]
  ext p
  by_cases hp : p = 2
  · subst p
    simp [Nat.factorization_pow, Nat.prime_two.factorization]
  · simp [Nat.factorization_pow, Nat.prime_two.factorization, hp]

omit [Nonempty T] in
/-- Bézout reduces the grid precision without changing any feasible loss. -/
theorem effective_grid :
    lossSet T d N m a b c true noG =
    lossSet T d N m a (min b (N * (denominator d c).factorization 2)) c true noG := by
  let q := denominator d c
  have hq : q ≠ 0 := by unfold q denominator; split <;> positivity
  have hp : ((Nat.gcd (2^b) (q^N) : ℕ) : ℝ) = (2:ℝ)^min b (N * q.factorization 2) := by exact_mod_cast grid_gcd b q N hq
  ext x
  constructor
  · rintro ⟨Z,H,D,E,hi,hz,hh,he,hx⟩
    obtain ⟨R,hr⟩ := image_scaled hi
    refine ⟨Nat.gcdA (2^b) (q^N) • Z + Nat.gcdB (2^b) (q^N) • R,H,D,E,hi,?_,hh,he,hx⟩
    have eq := congrArg (Int.cast (R:=ℝ)) (Nat.gcd_eq_gcd_ab (2^b) (q^N))
    push_cast at eq
    have hc : ∀ (u v : ℤ), castZ (u • Z + v • R) = (u:ℝ) • castZ Z + (v:ℝ) • castZ R := by
      intro u v
      ext
      simp [castZ]
    rw [hc,hz,hr,smul_smul,smul_smul,← add_smul]
    congr 1
    rw [← hp,eq]
    ring
  · rintro ⟨Z,H,D,E,hi,hz,hh,he,hx⟩
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_left (2^b) (q^N)
    refine ⟨(k:ℤ) • Z,H,D,E,hi,?_,hh,he,hx⟩
    have hc : castZ ((k:ℤ) • Z) = (k:ℝ) • castZ Z := by ext; simp [castZ]
    rw [hc,hz,← hp,smul_smul,mul_comm]
    congr 1
    exact_mod_cast hk.symm

end PLGADistortion
