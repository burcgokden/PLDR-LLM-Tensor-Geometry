module
public import SliceCore.Descent

/-! Integer specialization. A single nonzero polynomial certifies a
full-row-rank chain. The pencil criterion then handles all primes,
although its local input matrices may differ at the exceptional primes. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Incidence
open Module Submodule Finset Matrix RestrictedImage Rectangular Pencil

theorem generic_field (ι : Type) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (a : ι → K),
      AlgebraicIndependent ℚ a := by
  let P := MvPolynomial ι ℚ
  let F := FractionRing P
  let L := AlgebraicClosure F
  have a := (IsTranscendenceBasis.mvPolynomial ι ℚ).1.map'
    (f:=IsScalarTower.toAlgHom ℚ P F) (IsFractionRing.injective P F)
  have b := a.map' (f:=IsScalarTower.toAlgHom ℚ F L) (algebraMap F L).injective
  exact ⟨L,inferInstance,inferInstance,inferInstance,_,b⟩

variable {I J O Q K : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype Q] [Field K]

def build {R : Type} [CommRing R] (V : Slice O I) (A : J → Q → I → R) :
    Matrix (Q × I) (J × O) R :=
  Matrix.of fun u j => ∑ x, A j.1 u.1 x * (V j.2 x u.2 : R)

omit [Fintype J] [Fintype Q] [Fintype O] in
theorem build_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : Slice O I)
    (A : J → Q → I → R) :
    (build V A).map f = build V (fun j q i => f (A j q i)) := by
  ext u v
  simp [build]

omit [Fintype J] [Fintype Q] [Fintype O] in
theorem build_int (V : Slice O I) (A : J → Q → I → ℤ) : build V A = system V A := by
  ext u v
  simp [build,system]

omit [Fintype J] [Fintype I] in
theorem chain_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Matrix I J R) (n : ℕ) :
    (chain A B n).map f = chain (A.map f) (B.map f) n := by
  ext u v
  simp only [chain,Matrix.map_apply,of_apply]
  split_ifs <;> simp

abbrev Vars (O I J Q : Type) (n : ℕ) :=
  (J × Q × I) ⊕ ((Fin n × (J × O)) × Fin (n+1) × (Q × I))

def poly {R : Type} [CommRing R] [DecidableEq I] [DecidableEq Q]
    (V : Slice O I) (B : J → Q → I → ℤ) (n : ℕ) (x : Vars O I J Q n → R) :=
  let A := build V (fun j q i => x (.inl (j,q,i)))
  let D := build V (fun j q i => (B j q i : R))
  let F := Matrix.of fun u v => x (.inr (u,v))
  (chain A D n * F).det

variable [DecidableEq I] [DecidableEq Q]

theorem poly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (V : Slice O I)
    (B : J → Q → I → ℤ) (n : ℕ) (x : Vars O I J Q n → R) :
    f (poly V B n x) = poly V B n (f ∘ x) := by
  unfold poly
  dsimp only
  rw [RingHom.map_det]
  change (Matrix.map (m:=Fin (n+1) × Q × I) (n:=Fin (n+1) × Q × I) _ f).det = _
  rw [Matrix.map_mul,chain_map,build_map,build_map]
  simp only [map_intCast,Function.comp_apply]
  rfl

theorem specialize (V : Slice O I) (B : J → Q → I → ℤ) (n : ℕ)
    (x : Vars O I J Q n → K) (h : poly V B n x ≠ 0) :
    ∃ A : J → Q → I → ℤ, ∃ F : Matrix (Fin n × J × O) (Fin (n+1) × Q × I) ℤ,
      (chain (system V A) (system V B) n * F).det ≠ 0 := by
  let P := poly V B n (MvPolynomial.X (R:=ℤ))
  have hn : P ≠ 0 := by
    intro e
    have H := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom K) x) e
    unfold P at H
    rw [poly_map,map_zero] at H
    apply h
    simpa only [Function.comp_def,MvPolynomial.eval₂Hom_X'] using H
  obtain ⟨u,hu⟩ : ∃ u, MvPolynomial.eval u P ≠ 0 := by
    by_contra! H
    exact hn (MvPolynomial.funext (fun a => by rw [map_zero,H]))
  unfold P at hu
  rw [poly_map] at hu
  simp only [Function.comp_def,MvPolynomial.eval_X,poly,Int.cast_id,build_int] at hu
  exact ⟨fun j q i => u (.inl (j,q,i)),Matrix.of fun y z => u (.inr (y,z)),hu⟩

theorem direction [CharZero K] {B : Matrix I J ℤ} {Y : Matrix J I ℤ}
    (hb : (B*Y).det ≠ 0) :
    Function.Surjective (B.map (Int.castRingHom K)).mulVec := by
  let f := Int.castRingHom K
  have hk : IsUnit ((B.map f)*(Y.map f)) := by
    rw [Matrix.isUnit_iff_isUnit_det,← Matrix.map_mul]
    change IsUnit (f.mapMatrix (B * Y)).det
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (by simpa [f] using hb)
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨Y.map f * ((B.map f)*(Y.map f))⁻¹,?_⟩
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hk)

variable {d n q l : ℕ}

theorem onto_build (c : Bool) (A : Fin l → Fin q → Word d n → K) (h : onto c A) :
    Function.Surjective (build (words (block d c) n) A).mulVec := by
  intro T
  obtain ⟨b,hb⟩ := h (Function.curry T)
  refine ⟨Function.uncurry b,?_⟩
  funext ⟨j,x⟩
  rw [← show _ = T (j,x) from hb j x]
  simp only [build, Matrix.mulVec, dotProduct, of_apply, Fintype.sum_prod_type,
    Function.uncurry,expand,LinearMap.coe_mk,AddHom.coe_mk,sum_mul,mul_sum,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pencil_line [CharZero K] (c : Bool) (gap : StrictRank K d c n q l)
    {a : Axis d n q l → K} (ha : AlgebraicIndependent ℚ a)
    (b : Fin l → Fin q → Word d n → ℤ) (s : K) :
    let V := words (block d c) n
    Function.Surjective (build V (fun i j u => a (i,j,u)) +
      s • (system V b).map (Int.castRingHom K)).mulVec := by
  intro V
  have e : build V (fun i j u => a (i,j,u)) + s • (system V b).map (Int.castRingHom K) =
      build V (move a b s) := by
    ext i j
    simp [build,system,move,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [e]
  exact onto_build c _ (onto_line c gap ha b s)

set_option maxHeartbeats 1000000 in
theorem certified_of_rank (c : Bool)
    (gap : ∀ (L : Type) [Field L] [CharZero L], StrictRank L d c n q l)
    (local_ok : ∀ p : ℕ, p.Prime → ∃ A : Fin l → Fin q → Word d n → ℤ,
      good p (system (words (block d c) n) A)) :
    Certificate (words (block d c) n) (Fin l) (Fin q) := by
  classical
  let V := words (block d c) n
  obtain ⟨b,Y,hb⟩ : ∃ (b : Fin l → Fin q → Word d n → ℤ)
      (Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ), (system V b * Y).det ≠ 0 := by
    obtain ⟨A,B,hB⟩ := local_ok 2 Nat.prime_two
    let Y : Matrix (Fin l × Box d c n) (Fin q × Word d n) ℤ :=
      Matrix.of fun j i => (B j i).val
    have hY : Y.map (Int.castRingHom (ZMod 2)) = B := by ext j i; simp [Y]
    have unit : ((system V A * Y).det : ZMod 2) = 1 := by
      change Int.castRingHom (ZMod 2) (system V A * Y).det = 1
      rw [RingHom.map_det]
      change ((system V A * Y).map (Int.castRingHom (ZMod 2))).det = 1
      unfold reduce at hB
      rw [Matrix.map_mul,hY,hB,Matrix.det_one]
    refine ⟨A,Y,?_⟩
    intro e
    rw [e,Int.cast_zero] at unit
    exact zero_ne_one unit
  obtain ⟨L,field,zero,closed,a,ha⟩ := generic_field (Axis d n q l)
  let A := build V (fun i j u => a (i,j,u))
  let D := (system V b).map (Int.castRingHom L)
  have ontoD : Function.Surjective D.mulVec := direction hb
  obtain ⟨k,hk⟩ := chain_full A D ontoD (pencil_line c (gap L) ha b)
  obtain ⟨F,hF⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hk
  let x : Vars (Box d c n) (Word d n) (Fin l) (Fin q) k → L :=
    Sum.elim a (fun u => F u.1 u.2)
  have e : D = build V (fun i j u => (b i j u : L)) := by
    unfold D
    rw [← build_int,build_map]
    rfl
  have hx : poly V b k x ≠ 0 := by
    unfold poly
    dsimp only [x,Sum.elim_inl,Sum.elim_inr]
    rw [← e]
    change (chain A D k * F).det ≠ 0
    rw [hF,det_one]
    exact one_ne_zero
  obtain ⟨u,T,hT⟩ := specialize V b k x hx
  refine ⟨u,b,Y,hb,⟨k,T,hT⟩,fun p hp => ?_⟩
  exact local_ok p (Nat.prime_of_mem_primeFactors hp)

/-- An integral rectangular surjection, valid simultaneously at every prime. -/
theorem rectangular_integer (hd : 1 ≤ d) (c : Bool)
    (capacity : (q+4)*(d+2)^n ≤ l*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    Covers (words (block d c) n) (Fin l) (Fin q) :=
  (certified_of_rank c (by
    intro L _ _ Z hz
    have ht : 0 < finrank L (LinearMap.range Z) := Nat.pos_of_ne_zero (fun h =>
      hz (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)))
    exact (Nat.add_le_add_left (by omega : 2 ≤ 4*finrank L (LinearMap.range Z)) _).trans
      (local_rank hd c Z capacity threshold)) (at_prime hd c capacity threshold)).covers

end IntegralSlices.Incidence
