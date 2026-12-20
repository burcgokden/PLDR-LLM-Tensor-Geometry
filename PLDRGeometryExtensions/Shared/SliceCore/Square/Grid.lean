module
public import Mathlib

/-! The multiplicity bound for a finite grid. We exhibit a nonzero
translated coefficient at every grid point and bound the sum of its
orders. The grid is any injective map from a finite alphabet. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Grid
open Finset MvPolynomial
variable {K : Type} [Field K] {n : ℕ} {T : Type} [Fintype T]

def shift {ι : Type} (x : ι → K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => X i + C (x i))

@[simp] theorem shift_X {ι : Type} (x : ι → K) (i : ι) :
    shift x (X i) = X i + C (x i) := by simp [shift]

@[simp] theorem shift_C {ι : Type} (x : ι → K) (b : K) :
    shift x (C b) = C b := by simp [shift]

theorem separate (x : Fin n → K) (b : K) (p : MvPolynomial (Fin (n+1)) K) :
    finSuccEquiv K n (shift (Fin.cons b x) p) =
      Polynomial.taylor (C b) ((finSuccEquiv K n p).map (shift x).toRingHom) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add _ _ h g => simp only [map_add,h,g,Polynomial.map_add]
  | mul_X f i h =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,Polynomial.taylor_mul,h]
    cases i using Fin.cases <;> simp [finSuccEquiv_apply]

def extract (p : Polynomial (MvPolynomial (Fin n) K)) (m : Fin n →₀ ℕ) : Polynomial K :=
  ∑ j ∈ range (p.natDegree+1), Polynomial.C ((p.coeff j).coeff m) * Polynomial.X^j

theorem extract_coeff (p : Polynomial (MvPolynomial (Fin n) K)) (m : Fin n →₀ ℕ) (i : ℕ) :
    (extract p m).coeff i = (p.coeff i).coeff m := by
  simp only [extract, Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < p.natDegree+1
  · simp [h]
  simp [h,Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

theorem extract_shift (p : Polynomial (MvPolynomial (Fin n) K)) (m : Fin n →₀ ℕ) (b : K)
    (i : ℕ) : (Polynomial.taylor b (extract p m)).coeff i =
      ((Polynomial.taylor (C b) p).coeff i).coeff m := by
  have e (j : ℕ) : (Polynomial.taylor (C b : MvPolynomial (Fin n) K) (Polynomial.X^j)).coeff i =
      C ((Polynomial.taylor b (Polynomial.X^j)).coeff i) := by
    rw [← Polynomial.coeff_map,Polynomial.map_taylor]
    simp
  unfold extract
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum,Polynomial.finsetSum_coeff,Polynomial.taylor_mul,Polynomial.taylor_C,
    Polynomial.coeff_C_mul,e,coeff_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm (p.coeff j),coeff_C_mul,mul_comm]


theorem root_sum (e : T → K) (inj : Function.Injective e) (p : Polynomial K) :
    ∑ t, p.rootMultiplicity (e t) ≤ p.natDegree := by
  classical
  simp_rw [← Polynomial.count_roots]
  apply le_trans _ (Polynomial.card_roots' p)
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    simp only [Multiset.count_cons, sum_add_distrib, Multiset.card_cons]
    have h : (∑ t, if e t = x then 1 else 0 : ℕ) ≤ 1 := by
      by_cases hh : ∃ t, e t = x
      · obtain ⟨t,rfl⟩ := hh
        simp [inj.eq_iff]
      simp [not_exists.mp hh]
    omega

theorem step (p : MvPolynomial (Fin (n+1)) K) (x : Fin n → K) (m : Fin n →₀ ℕ)
    (hm : (shift x (finSuccEquiv K n p).leadingCoeff).coeff m ≠ 0) :
    ∃ g : Polynomial K, g ≠ 0 ∧ g.natDegree ≤ (finSuccEquiv K n p).natDegree ∧
      ∀ b : K, (shift (Fin.cons b x) p).coeff (m.cons (g.rootMultiplicity b)) ≠ 0 := by
  let F := finSuccEquiv K n p
  let P := F.map (shift x).toRingHom
  let g := extract P m
  have hc (i : ℕ) : g.coeff i = (shift x (F.coeff i)).coeff m := by
    simp only [g,P,extract_coeff,Polynomial.coeff_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  have hn : g ≠ 0 := by
    intro h
    apply hm
    change (shift x (F.coeff F.natDegree)).coeff m = 0
    rw [← hc,h,Polynomial.coeff_zero]
  refine ⟨g,hn,Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_,?_⟩
  · intro i hi
    rw [hc,Polynomial.coeff_eq_zero_of_natDegree_lt (show F.natDegree < i from hi),map_zero]
    simp
  intro b
  rw [← finSuccEquiv_coeff_coeff,separate,← extract_shift]
  change (Polynomial.taylor b g).coeff (g.rootMultiplicity b) ≠ 0
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply,
    Polynomial.coeff_natTrailingDegree_ne_zero]
  exact mt (Polynomial.taylor_eq_zero _ _).mp hn


theorem cons_degree (m : Fin n →₀ ℕ) (i : ℕ) :
    Finsupp.degree (m.cons i) = i + Finsupp.degree m :=
  Finsupp.sum_cons n m i

set_option maxHeartbeats 600000 in
theorem grid (e : T → K) (inj : Function.Injective e)
    (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    ∃ a : (Fin n → T) → (Fin n →₀ ℕ),
      (∀ x, (shift (e ∘ x) p).coeff (a x) ≠ 0) ∧
      (∑ x, Finsupp.degree (a x)) * Fintype.card T ≤ Fintype.card T ^ n * p.totalDegree := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_, by simp⟩
    intro x
    have h : shift (e ∘ x) p = p := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C => simp
      | add _ _ h g => simp [h,g]
      | mul_X _ i _ => exact Fin.elim0 i
    rw [h]
    intro h0
    apply hp
    ext m
    rw [Subsingleton.elim m 0,h0]
    simp
  | succ n ih =>
    let F := finSuccEquiv K n p
    have ne : F ≠ 0 := fun h => hp ((finSuccEquiv K n).injective (h.trans (map_zero _).symm))
    have lc : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ne
    have deg : F.leadingCoeff.totalDegree + F.natDegree ≤ p.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le p F.natDegree lc
    obtain ⟨m,hm,bd⟩ := ih F.leadingCoeff lc
    choose g _ hg good using fun y => step p (e ∘ y) (m y) (hm y)
    let a (x : Fin (n+1) → T) :=
      let y : Fin n → T := fun i => x i.succ
      (m y).cons ((g y).rootMultiplicity (e (x 0)))
    let q := Fintype.card T
    refine ⟨a,?_,?_⟩
    · intro x
      have eq : e ∘ x = Fin.cons (e (x 0)) (e ∘ fun i : Fin n => x i.succ) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [eq]
      exact good _ _
    have eq : ∑ x, Finsupp.degree (a x) =
        ∑ y, ∑ t, ((g y).rootMultiplicity (e t) + Finsupp.degree (m y)) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => T)).sum_comp (fun x => Finsupp.degree (a x)),
        Fintype.sum_prod_type_right]
      simp [a,Fin.consEquiv,cons_degree]
    have hh : (∑ x, Finsupp.degree (a x)) ≤
        q^n*F.natDegree + (∑ y, Finsupp.degree (m y))*q := by
      rw [eq]
      apply le_trans (b:=∑ y, (F.natDegree + q * Finsupp.degree (m y)))
      · apply sum_le_sum
        intro y _
        rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
        exact Nat.add_le_add_right ((root_sum e inj (g y)).trans (hg y)) _
      simp [sum_add_distrib,← sum_mul,q,mul_comm (Fintype.card T)]
    calc
      _ ≤ (q^n*F.natDegree + q^n*F.leadingCoeff.totalDegree)*q :=
        Nat.mul_le_mul_right _ (hh.trans (Nat.add_le_add_left bd _))
      _ = q^(n+1)*(F.leadingCoeff.totalDegree + F.natDegree) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ deg


end IntegralSlices.Grid
