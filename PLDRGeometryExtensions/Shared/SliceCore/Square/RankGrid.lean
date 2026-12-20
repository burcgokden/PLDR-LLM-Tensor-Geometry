module
public import SliceCore.Square.Grid

/-! Expected deficiency in the rank of a linear matrix on a grid. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Grid
open Finset MvPolynomial Module
variable {K : Type} [Field K] {n w : ℕ}
abbrev Poly (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev Mat (R : Type) (w : ℕ) := Matrix (Fin w) (Fin w) R

theorem prod_order {ι : Type} (s : Finset ι) (f : ι → Poly K n)
    (b : ι → ℕ) (hb : ∀ i, ∀ m, (f i).coeff m ≠ 0 → b i ≤ Finsupp.degree m)
    (m : Fin n →₀ ℕ) (h : (∏ i ∈ s, f i).coeff m ≠ 0) :
    ∑ i ∈ s, b i ≤ Finsupp.degree m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    rw [prod_insert ha,coeff_mul] at h
    obtain ⟨⟨i,j⟩,hj,hp⟩ := exists_ne_zero_of_sum_ne_zero h
    have eq : i+j = m := by simpa using hj
    rw [← eq,map_add]
    exact Nat.add_le_add (hb _ _ (left_ne_zero_of_mul hp)) (ih _ (right_ne_zero_of_mul hp))

theorem det_degree (A : Mat (Poly K n) w) (h : ∀ i j, (A i j).totalDegree ≤ 1) :
    A.det.totalDegree ≤ w := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have h₁ : (∏ j, A (σ j) j).totalDegree ≤ w := by
    apply (totalDegree_finsetProd _ _).trans
    exact (Finset.sum_le_sum fun j _ => h (σ j) j).trans_eq (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using h₁

theorem det_order (A : Mat (Poly K n) w) (b : Fin w → ℕ)
    (hb : ∀ i j, ∀ m, (A i j).coeff m ≠ 0 → b j ≤ Finsupp.degree m)
    (m : Fin n →₀ ℕ) (h : A.det.coeff m ≠ 0) : ∑ i, b i ≤ Finsupp.degree m := by
  rw [Matrix.det_apply,coeff_sum] at h
  obtain ⟨σ,_,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  apply prod_order univ (fun j => A (σ j) j) b (fun j => hb _ _) m
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using hp

set_option maxHeartbeats 500000 in
theorem deficiency (A : Mat (Poly K n) w) (m : Fin n →₀ ℕ) (h : A.det.coeff m ≠ 0) :
    w - (constantCoeff.mapMatrix A).rank ≤ Finsupp.degree m := by
  let M := constantCoeff.mapMatrix A
  obtain ⟨V,U,e,hv,hu,hn⟩ := Matrix.exists_rank_normal_form M
  let B := C.mapMatrix V * A * C.mapMatrix U
  have hb : B.det.coeff m ≠ 0 := by
    have v := ((Matrix.isUnit_iff_isUnit_det V).mp hv).ne_zero
    have u := ((Matrix.isUnit_iff_isUnit_det U).mp hu).ne_zero
    unfold B
    rw [Matrix.det_mul,Matrix.det_mul,← RingHom.map_det,← RingHom.map_det,
      mul_comm _ (C U.det),coeff_C_mul,coeff_C_mul]
    exact mul_ne_zero u (mul_ne_zero v h)
  let b : Fin w → ℕ := fun i => Sum.elim (fun _ => 0) (fun _ => 1) (e i)
  have sum : ∑ i, b i = w - M.rank := by
    unfold b
    rw [Equiv.sum_comp e,Fintype.sum_sum_type]
    simp
  change w - M.rank ≤ _
  rw [← sum]
  apply det_order B b _ m hb
  intro i j a ha
  have aux (D : Mat K w) : constantCoeff.mapMatrix (C.mapMatrix D : Mat (Poly K n) w) = D := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  have form : constantCoeff.mapMatrix B = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    unfold B
    rw [map_mul,map_mul,aux,aux,← hn]
  unfold b
  cases he : e j with
  | inl => exact Nat.zero_le _
  | inr =>
    apply Nat.pos_of_ne_zero
    intro hh
    have z := (Finsupp.degree_eq_zero_iff a).mp hh
    subst a
    apply ha
    rw [← constantCoeff_eq]
    change constantCoeff.mapMatrix B i j = _
    rw [form,Matrix.submatrix_apply,he]
    cases e i <;> simp

def generic (M : (Fin n → K) →ₗ[K] Mat K w) : Mat (Poly K n) w :=
  Matrix.of fun i j => ∑ k : Fin n, X k * C (M (Pi.single k 1) i j)

theorem eval_generic (M : (Fin n → K) →ₗ[K] Mat K w) (x : Fin n → K) :
    constantCoeff.mapMatrix ((shift x).toRingHom.mapMatrix (generic M)) = M x := by
  have e : ∑ k, x k • (Pi.single k (1:K) : Fin n → K) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  ext i j
  conv_rhs => rw [← e,map_sum]
  simp [generic,RingHom.mapMatrix_apply,Matrix.sum_apply]

theorem matrix_grid {T : Type} [Fintype T] (e : T → K) (inj : Function.Injective e)
    (M : (Fin n → K) →ₗ[K] Mat K w) (x : Fin n → K) (h : (M x).det ≠ 0) :
    (∑ y : Fin n → T, (w - (M (e ∘ y)).rank)) * Fintype.card T ≤ Fintype.card T ^ n * w := by
  have hd : (generic M).det ≠ 0 := by
    intro he
    apply h
    rw [← eval_generic M x,← RingHom.map_det,← RingHom.map_det,he,map_zero,map_zero]
  have hs : (generic M).det.totalDegree ≤ w := by
    apply det_degree
    intro i j
    simp only [generic,Matrix.of_apply]
    apply totalDegree_finsetSum_le
    intro k _
    apply (totalDegree_mul _ _).trans
    simp
  obtain ⟨a,ha,b⟩ := grid e inj _ hd
  apply le_trans _ (b.trans (Nat.mul_le_mul_left _ hs))
  apply Nat.mul_le_mul_right
  apply sum_le_sum
  intro y _
  rw [← eval_generic M (e ∘ y)]
  apply deficiency _ _
  rw [← RingHom.map_det]
  exact ha y


set_option maxHeartbeats 600000 in
theorem linear_grid {T V W : Type} [Fintype T] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (e : T → K) (inj : Function.Injective e)
    (F : (Fin n → K) →ₗ[K] V →ₗ[K] W) (x : Fin n → K)
    (hx : finrank K (LinearMap.range (F x)) = w) :
    (∑ y : Fin n → T, (w - finrank K (LinearMap.range (F (e ∘ y))))) * Fintype.card T ≤
      Fintype.card T ^ n * w := by
  let U := LinearMap.range (F x)
  let iso := LinearEquiv.ofFinrankEq (R:=K) U (Fin w → K) (by simp [U,hx])
  obtain ⟨Q,hQ⟩ := LinearMap.exists_rightInverse_of_surjective (F x).rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,v,rfl⟩; exact ⟨v,rfl⟩))
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let B := iso.toLinearMap.comp P
  let D := Q.comp iso.symm.toLinearMap
  let A : (Fin n → K) →ₗ[K] ((Fin w → K) →ₗ[K] Fin w → K) :=
    { toFun := fun a => B.comp ((F a).comp D)
      map_add' := by intro a b; ext; simp
      map_smul' := by intro c a; ext; simp }
  let M : (Fin n → K) →ₗ[K] Mat K w := LinearMap.toMatrix'.toLinearMap.comp A
  have good : (M x).det ≠ 0 := by
    have eq : A x = LinearMap.id := by
      apply LinearMap.ext
      intro z
      change iso (P (U.subtype ((F x).rangeRestrict (Q (iso.symm z))))) = z
      rw [show (F x).rangeRestrict (Q (iso.symm z)) = iso.symm z
            from LinearMap.congr_fun hQ (iso.symm z),
          show P (U.subtype (iso.symm z)) = iso.symm z from LinearMap.congr_fun hP (iso.symm z)]
      simp
    change (LinearMap.toMatrix' (A x)).det ≠ 0
    rw [eq,LinearMap.toMatrix'_id,Matrix.det_one]
    exact one_ne_zero
  have bound (a : Fin n → K) : (M a).rank ≤ finrank K (LinearMap.range (F a)) := by
    change (LinearMap.toMatrix' (A a)).rank ≤ _
    rw [← Matrix.finrank_range_mulVecLin]
    rw [LinearMap.mulVecLin_toMatrix']
    change finrank K (LinearMap.range (B.comp ((F a).comp D))) ≤ _
    rw [LinearMap.range_comp]
    apply (Submodule.finrank_map_le _ _).trans
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  refine le_trans ?_ (matrix_grid e inj M x good)
  apply Nat.mul_le_mul_right
  exact sum_le_sum fun i _ => Nat.sub_le_sub_left (bound _) _


theorem linear_grid_index {T V W I : Type} [Fintype T] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (e : T → K) (inj : Function.Injective e)
    (F : (I → K) →ₗ[K] V →ₗ[K] W) (x : I → K) (hx : finrank K (LinearMap.range (F x)) = w) :
    (∑ y : I → T, (w - finrank K (LinearMap.range (F (e ∘ y))))) * Fintype.card T ≤
      Fintype.card (I → T) * w := by
  let g := Fintype.equivFin I
  let B : (Fin (Fintype.card I) → K) →ₗ[K] (I → K) :=
    { toFun := fun a => a ∘ g
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have rank : finrank K (LinearMap.range ((F.comp B) (x ∘ g.symm))) = w := by
    change finrank K (LinearMap.range (F ((x ∘ g.symm) ∘ g))) = w
    rw [Function.comp_assoc, g.symm_comp_self,Function.comp_id,hx]
  have h := linear_grid e inj _ _ rank
  rw [Fintype.card_fun,← (Equiv.arrowCongr g.symm (Equiv.refl T)).sum_comp
    (fun y => w - finrank K (LinearMap.range (F (e ∘ y))))]
  exact h


end IntegralSlices.Grid
