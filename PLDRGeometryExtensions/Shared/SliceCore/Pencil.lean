module

public import SliceCore.FiniteTest

/-! Selection of one integral matrix in a linear system. A surjective
homogeneous pencil in characteristic zero and finitely many separate
local certificates suffice. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Pencil
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def reduce (p : ℕ) (M : Matrix I J ℤ) := M.map (Int.castRingHom (ZMod p))

def good (p : ℕ) (M : Matrix I J ℤ) : Prop :=
  ∃ Y : Matrix J I (ZMod p), reduce p M * Y = 1

theorem right {p : ℕ} (hp : p.Prime) (A : Matrix I J ℤ) (D : Matrix J I ℤ)
    (h : ¬ p ∣ (A*D).det.natAbs) : good p A := by
  have : Fact p.Prime := ⟨hp⟩
  have e : (reduce p A * reduce p D).det ≠ 0 := by
    unfold reduce
    rw [← Matrix.map_mul,← RingHom.mapMatrix_apply,← RingHom.map_det]
    intro hz
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd (A*D).det p).mp hz
    exact h (by simpa using Int.natAbs_dvd_natAbs.mpr ht)
  exact ⟨reduce p D * (reduce p A * reduce p D)⁻¹,
    by rw [← Matrix.mul_assoc]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr e)⟩

theorem crt (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (a : ℕ → ℕ) :
    ∃ k : ℕ, ∀ p ∈ S, (k : ZMod p) = a p := by
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset a id S (fun p h => (hs p h).ne_zero)
    (fun _ hp _ hq h => (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr h)
  exact ⟨k,fun p h => (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hk p h)⟩

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem interpolate (V : Submodule ℤ (Matrix I J ℤ)) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p) (M : ℕ → Matrix I J ℤ) (hm : ∀ p ∈ S, M p ∈ V) :
    ∃ A ∈ V, ∀ p ∈ S, reduce p A = reduce p (M p) := by
  choose k hk using fun r : ℕ => crt S hs (fun p => if r=p then 1 else 0)
  refine ⟨∑ r ∈ S, (k r : ℤ) • M r, V.sum_mem fun r h => V.smul_mem _ (hm r h),?_⟩
  intro p hp
  ext i j
  simp only [reduce,Matrix.map_apply,Int.coe_castRingHom,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  simp [fun r => hk r p hp,ite_mul,hp]

theorem shift {p : ℕ} (hp : p.Prime) (hbig : Fintype.card I < p)
    (A B : Matrix I J (ZMod p)) (Y : Matrix J I (ZMod p)) (hy : B*Y = 1) :
    ∃ t : ℕ, ∃ R : Matrix J I (ZMod p), (A+(t : ZMod p) • B)*R = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let M := -(A*Y)
  have hs : ∃ u : ZMod p, M.charpoly.eval u ≠ 0 := by
    by_contra! e
    have ht : (univ : Finset (ZMod p)) ⊆ M.charpoly.roots.toFinset := by
      intro u _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots M.charpoly_monic.ne_zero]
      exact e u
    have h := (Finset.card_le_card ht).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' M.charpoly))
    rw [Finset.card_univ,ZMod.card,Matrix.charpoly_natDegree_eq_dim] at h
    omega
  obtain ⟨u,hu⟩ := hs
  have e : (A+u • B)*Y = Matrix.scalar I u - M := by
    have h : u • (1 : Matrix I I (ZMod p)) = Matrix.scalar I u := by
      ext i j
      simp [Matrix.one_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
    rw [Matrix.add_mul,Matrix.smul_mul,hy,h]
    simp [M,add_comm]
  rw [Matrix.eval_charpoly,← e] at hu
  refine ⟨u.val,Y * ((A+u • B)*Y)⁻¹,?_⟩
  rw [ZMod.natCast_zmod_val,← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu)


def chain {R : Type} [CommRing R] (A B : Matrix I J R) (l : ℕ) :
    Matrix (Fin (l+1) × I) (Fin l × J) R := Matrix.of fun a b =>
  (if a.1=b.1.castSucc then A a.2 b.2 else 0) + (if a.1=b.1.succ then B a.2 b.2 else 0)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem reduce_chain (p : ℕ) (A B : Matrix I J ℤ) (l : ℕ) :
    reduce p (chain A B l) = chain (reduce p A) (reduce p B) l := by
  ext r c
  simp only [chain,reduce,Matrix.map_apply,Matrix.of_apply]
  split_ifs <;> simp

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem reduce_line (p : ℕ) (A B : Matrix I J ℤ) (t : ℕ) :
    reduce p (A+(t : ℤ) • B) = reduce p A + (t : ZMod p) • reduce p B := by
  ext r c
  simp [reduce]

def evalRow (K : Type) [DecidableEq K] {R : Type} [CommRing R] (l : ℕ) (t : R) :
    Matrix K (Fin l × K) R := Matrix.of fun i k => if k.2=i then t^k.1.val else 0

def sectionRow (K : Type) [DecidableEq K] {R : Type} [CommRing R] (l : ℕ) :
    Matrix (Fin (l+1) × K) K R := Matrix.of fun k j =>
    if k.1 = 0 then (1 : Matrix K K R) k.2 j else 0

theorem eval_chain [DecidableEq J] {R : Type} [CommRing R] (A B : Matrix I J R)
    (l : ℕ) (t : R) :
    evalRow I (l+1) t * chain A B l = (A + t • B) * evalRow J l t := by
  ext i ⟨a,j⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,evalRow,chain,ite_mul,mul_ite,mul_add,
    Finset.sum_add_distrib,pow_succ]
  ring

theorem eval_section {R : Type} [CommRing R] (l : ℕ) (t : R) :
    evalRow I (l+1) t * sectionRow I (R:=R) l = (1 : Matrix I I R) := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_prod_type,evalRow,sectionRow,ite_mul,mul_ite]

theorem at_point {p : ℕ} {A B : Matrix I J ℤ} {l : ℕ}
    (h : good p (chain A B l)) (t : ℕ) : good p (A+(t:ℤ) • B) := by
  classical
  obtain ⟨C,hc⟩ := h
  rw [reduce_chain] at hc
  refine ⟨evalRow J l (t:ZMod p) * C * sectionRow I (R:=ZMod p) l,?_⟩
  rw [reduce_line, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← eval_chain, Matrix.mul_assoc _ (chain _ _ l) C,
      hc, Matrix.mul_one, eval_section]


theorem det_eq_mod {p : ℕ} {A A' : Matrix I J ℤ} (h : reduce p A' = reduce p A)
    (F : Matrix J I ℤ) :
    ((A'*F).det : ZMod p) = ((A*F).det : ZMod p) := by
  change Int.castRingHom (ZMod p) (A'*F).det = Int.castRingHom (ZMod p) (A*F).det
  rw [RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
    Matrix.map_mul,Matrix.map_mul]
  unfold reduce at h
  rw [h]

def exceptions (B : Matrix I J ℤ) (Y : Matrix J I ℤ) : Finset ℕ :=
  ((Fintype.card I).factorial * (B*Y).det.natAbs).primeFactors

theorem choices (V : Submodule ℤ (Matrix I J ℤ)) {A B : Matrix I J ℤ}
    (ha : A ∈ V) (l : ℕ) (F : Matrix (Fin l × J) (Fin (l+1) × I) ℤ)
    (hf : (chain A B l * F).det ≠ 0) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (hc : ∀ p ∈ S, ∃ M ∈ V, good p M) :
    ∃ A' ∈ V, (chain A' B l * F).det ≠ 0 ∧ ∀ p ∈ S, good p A' := by
  let z := (chain A B l * F).det
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (z.natAbs + S.sup id + 1)
  have hqn : q ∉ S := by
    intro h
    have hle : q ≤ S.sup id := Finset.le_sup (f:=id) h
    omega
  choose! M hm hg using hc
  obtain ⟨A',ha',he⟩ := interpolate V (insert q S)
    (by simp [hprime]; exact hs) (fun p => if p=q then A else M p)
    (by
      intro p hp
      split_ifs with e
      · exact ha
      · exact hm p ((mem_insert.mp hp).resolve_left e))
  refine ⟨A',ha',?_,?_⟩
  · have e : reduce q A' = reduce q A := by simpa using he q (mem_insert_self _ _)
    have h : reduce q (chain A' B l) = reduce q (chain A B l) := by
      rw [reduce_chain,reduce_chain,e]
    intro hz
    have hz' : (z : ZMod q) = 0 := by
      simpa [hz] using (det_eq_mod h F).symm
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
    have hd : q ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
    have hpos : z.natAbs > 0 := Int.natAbs_pos.mpr hf
    have := Nat.le_of_dvd hpos hd
    omega
  intro p hp
  have hne : p ≠ q := fun e => hqn (e ▸ hp)
  unfold good
  rw [he p (mem_insert_of_mem hp)]
  simp only [hne,↓reduceIte]
  exact hg p hp


theorem select (V : Submodule ℤ (Matrix I J ℤ)) {A B : Matrix I J ℤ}
    (ha : A ∈ V) (hb : B ∈ V) (Y : Matrix J I ℤ) (hy : (B*Y).det ≠ 0)
    (l : ℕ) (F : Matrix (Fin l × J) (Fin (l+1) × I) ℤ) (hf : (chain A B l * F).det ≠ 0)
    (hc : ∀ p ∈ exceptions B Y, ∃ M ∈ V, good p M) :
    ∃ M ∈ V, ∃ R : Matrix J I ℤ, M * R = 1 := by
  let S := exceptions B Y
  have hs : ∀ p ∈ S, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  obtain ⟨A',ha',hf',hgood⟩ := choices V ha l F hf S hs hc
  let T := (chain A' B l * F).det.natAbs.primeFactors
  have ht : ∀ p ∈ T, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have can : ∀ p ∈ T, ∃ t : ℕ, ∃ R : Matrix J I (ZMod p),
      (reduce p A'+(t : ZMod p) • reduce p B)*R = 1 := by
    intro p h
    by_cases hs' : p ∈ S
    · exact ⟨0,by simpa [good] using hgood p hs'⟩
    have hp := ht p h
    have nd : ¬ p ∣ (Fintype.card I).factorial * (B*Y).det.natAbs :=
      fun he => hs' (Nat.mem_primeFactors.mpr
        ⟨hp,he,mul_ne_zero (Nat.factorial_ne_zero _) (Int.natAbs_ne_zero.mpr hy)⟩)
    have hbig : Fintype.card I < p := lt_of_not_ge fun le =>
      nd (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos le) _)
    obtain ⟨Z,hz⟩ := right hp B Y (fun d => nd (dvd_mul_of_dvd_right d _))
    exact shift hp hbig _ _ Z hz
  choose! t ht' using can
  obtain ⟨k,hk⟩ := crt T ht t
  refine ⟨A'+(k:ℤ) • B,V.add_mem ha' (V.smul_mem _ hb), (local_global _).mpr ?_⟩
  intro p hp
  change good p _
  by_cases h : p ∈ T
  · unfold good
    rw [reduce_line,hk p h]
    exact ht' p h
  exact at_point (right hp _ F (fun d => h (Nat.mem_primeFactors.mpr
    ⟨hp,d,Int.natAbs_ne_zero.mpr hf'⟩))) k


variable {O Q : Type} [Fintype O] [Fintype Q] [DecidableEq Q]

def linearSystem (V : Slice O I) (J Q : Type) :
    (J → Q → I → ℤ) →ₗ[ℤ] Matrix (Q × I) (J × O) ℤ where
  toFun := system V
  map_add' := by
    intro a b
    ext i j
    simp [system,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a b
    ext i j
    simp [system,Finset.mul_sum,mul_assoc]

/-- Only finitely many primes require local choices once a pencil is given.
The coefficients supplied at those primes may be different. -/
def Certificate (V : Slice O I) (J Q : Type) [Fintype J] [Fintype Q] [DecidableEq Q] : Prop :=
  ∃ (a b : J → Q → I → ℤ) (Y : Matrix (J × O) (Q × I) ℤ),
    ((system V b)*Y).det ≠ 0 ∧
    (∃ (l : ℕ) (F : Matrix (Fin l × (J × O)) (Fin (l+1) × (Q × I)) ℤ),
      (chain (system V a) (system V b) l * F).det ≠ 0) ∧
    ∀ p ∈ exceptions (system V b) Y, ∃ u : J → Q → I → ℤ, good p (system V u)

theorem Certificate.covers {V : Slice O I} (h : Certificate V J Q) : Covers V J Q := by
  obtain ⟨a,b,Y,hy,⟨l,F,hf⟩,hp⟩ := h
  obtain ⟨M,⟨u,rfl⟩,he⟩ := select (linearSystem V J Q).range
    (A:=system V a) (B:=system V b) ⟨a,rfl⟩ ⟨b,rfl⟩ Y hy l F hf (by
      intro p h
      obtain ⟨x,hx⟩ := hp p h
      exact ⟨system V x,⟨x,rfl⟩,hx⟩)
  exact (covers_iff _).mpr ⟨u,Matrix.mulVec_surjective_iff_exists_right_inverse.mpr he⟩

def AtCeiling (d : ℕ) (c : Bool) (N : ℕ) : Prop :=
  Certificate (words (block d c) N) (Fin (ceiling d c N)) (Fin N → Index d)

theorem threshold {d N m : ℕ} {c : Bool} (h : AtCeiling d c N)
    (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] :
    (SiteRecovery T d c N m ↔ ceiling d c N ≤ m) ∧
    (IntegralRecovery d c N m ↔ ceiling d c N ≤ m) :=
  Realizes.threshold (Certificate.covers h) T m

end IntegralSlices.Pencil
