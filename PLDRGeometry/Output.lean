import PLDRGeometry.Bridge

/-! The two output indices belong to one party. We work with one token block.
The shared token wire contributes to the calibrated price and cancels from
the squared cosine. We distinguish local monotonicity from correlation. -/
noncomputable section
open Finset Matrix
namespace PLDR.Wires

variable {I : Type} [Fintype I]
abbrev Mat (I : Type) := Matrix I I ℝ

def slice (X : Block I I) (a b : I) : Mat I :=
  Matrix.of fun i j => X a i j b

def post (F : Mat I →ₗ[ℝ] Mat I) (X : Block I I) : Block I I :=
  fun a i => Matrix.of fun j b => F (slice X a b) i j

omit [Fintype I] in
theorem post_zero (F : Mat I →ₗ[ℝ] Mat I) : post F 0 = 0 := by
  have h (a b : I) : slice (0 : Block I I) a b = 0 := by ext; rfl
  funext a i
  ext j b
  simp [post,h]

omit [Fintype I] in
theorem slice_post (F : Mat I →ₗ[ℝ] Mat I) (X : Block I I) (a b : I) :
    slice (post F X) a b = F (slice X a b) := rfl

def symRight (P : Mat I) : Mat I →ₗ[ℝ] Mat I where
  toFun M := (2⁻¹ : ℝ) • ((M + Mᵀ) * Pᵀ)
  map_add' M N := by
    simp only [transpose_add, add_mul, smul_add]
    abel
  map_smul' t M := by
    simp only [RingHom.id_apply, transpose_smul, ← smul_add, smul_mul_assoc]
    exact smul_comm _ _ _

def recover (E : Mat I) : Mat I →ₗ[ℝ] Mat I where
  toFun R := R + Rᵀ * E
  map_add' X Y := by simp only [transpose_add,add_mul]; abel
  map_smul' t X := by
    simp only [RingHom.id_apply, transpose_smul, smul_mul_assoc, smul_add]

variable [DecidableEq I]

abbrev full (I : Type) [DecidableEq I] : Block I I := wire (1 : Mat I)
abbrev polar (P : Mat I) := mid (wire P) (swapped P)

omit [Fintype I] in
theorem wire_apply (P : Mat I) (a i j b : I) :
    wire P a i j b = if i = a then P j b else 0 := by
  by_cases h : i = a <;> simp [wire,h]

theorem output_action (P : Mat I) :
    post (symRight P) (full I) = polar P := by
  funext a i
  ext j b
  simp only [post, symRight, LinearMap.coe_mk, AddHom.coe_mk, polar, mid,
    slice, full, wire_apply, swapped, of_apply, smul_apply, smul_eq_mul, add_mul,
    Matrix.add_apply, Matrix.mul_apply, transpose_apply, ite_apply, Matrix.zero_apply,
    Matrix.one_apply, ite_mul, zero_mul, one_mul]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  ring

/-- On a symmetric slice L, R = LC recovers the projection L - ELE. -/
theorem recover_identity (L E : Mat I) (hl : Lᵀ = L) (he : Eᵀ = E) :
    recover E (L * (1 - E)) = L - E * L * E := by
  change L * (1 - E) + (L * (1 - E))ᵀ * E = _
  rw [transpose_mul,transpose_sub,transpose_one,he,hl]
  simp only [mul_sub,sub_mul,Matrix.one_mul,Matrix.mul_one]
  abel

def average (I : Type) [Fintype I] : Mat I :=
  Matrix.of fun _ _ => 1 / (Fintype.card I : ℝ)

def flat (I : Type) [Fintype I] : Block I I :=
  fun _ _ => Matrix.of fun _ _ => (1 / (Fintype.card I : ℝ))^2

theorem centering_eq : centering I = 1 - average I := by
  ext i j
  simp [centering, average, Matrix.one_apply]

omit [Fintype I] in
theorem sym_slice (a b : I) :
    (slice (polar (1 : Mat I)) a b)ᵀ = slice (polar (1 : Mat I)) a b := by
  ext i j
  simp only [transpose_apply,polar,mid,wire_apply,swapped,slice,of_apply,Matrix.one_apply]
  split_ifs <;> ring

theorem constant_block (a b i j : I) :
    (average I * slice (polar (1 : Mat I)) a b * average I) i j =
      (1 / (Fintype.card I : ℝ))^2 := by
  simp only [Matrix.mul_apply, average, of_apply, slice, polar, mid, wire_apply, swapped,
    ite_apply, Matrix.zero_apply, Matrix.one_apply, add_div, mul_add, Finset.sum_add_distrib,
    add_mul, ite_div, zero_div, mul_ite, ite_mul, mul_zero, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum, mul_ite, ite_mul]
  ring

theorem center_slice (a b : I) :
    slice (polar (centering I)) a b =
      slice (polar (1 : Mat I)) a b * (1 - average I) := by
  rw [← output_action, ← output_action, slice_post, slice_post]
  simp only [symRight, LinearMap.coe_mk, AddHom.coe_mk, centering_eq, transpose_sub,
    transpose_one, Matrix.mul_one, smul_mul_assoc]
  have h : (average I)ᵀ = average I := by ext; rfl
  rw [h]

theorem recover_centered :
    post (recover (average I)) (polar (centering I)) = polar 1 - flat I := by
  have h : (average I)ᵀ = average I := by ext; rfl
  funext a i
  ext j b
  change recover (average I) (slice (polar (centering I)) a b) i j =
    slice (polar (1 : Mat I)) a b i j - (1 / (Fintype.card I : ℝ))^2
  rw [center_slice, recover_identity _ _ (sym_slice _ _) h, sub_apply, constant_block]

variable [Nonempty I]

def symDim (I : Type) [Fintype I] : ℝ :=
  (Fintype.card I : ℝ) * (Fintype.card I + 1 : ℝ) / 2

omit [Nonempty I] in
theorem full_overlap :
    dot (polar 1) (full I) = symDim I ∧ dot (polar 1) (polar (1 : Mat I)) = symDim I := by
  have h := overlap (I := I) (K := I) 1 (by simp)
  dsimp only [polar, full, symDim]
  simp only [transpose_one,Matrix.one_mul] at h
  rw [h.2.2,h.2.1]
  constructor <;> ring

theorem flat_overlap :
    dot (flat I) (full I) = 1 ∧ dot (flat I) (swapped 1) = 1 ∧
      dot (flat I) (flat I) = 1 := by
  have hd : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [dot_entries,flat,full,wire_apply,swapped,of_apply,Matrix.one_apply,
    mul_ite,mul_zero,mul_one]
  simp [sum_ite_eq, sum_ite_eq', mul_ite, ite_mul]
  constructor <;> field_simp <;> ring

theorem centered_overlap :
    let Z := post (recover (average I)) (polar (centering I))
    dot Z (full I) = symDim I - 1 ∧ dot Z Z = symDim I - 1 := by
  dsimp only
  rw [recover_centered]
  obtain ⟨ha,hb,hc⟩ := flat_overlap (I := I)
  obtain ⟨hd,he⟩ := full_overlap (I := I)
  have hf : dot (polar 1) (flat I) = 1 := by
    unfold polar
    rw [mid_dot, dot_sym (wire _) _, dot_sym (swapped _) _, hb]
    change (dot (flat I) (full I) + _) / _ = _
    rw [ha]; norm_num
  constructor
  · rw [dot_sub,hd,ha]
  · rw [dot_sub, dot_sym (polar _) _, dot_sub, dot_sym (flat I) (_ - _),
        dot_sub, he,hf,dot_sym (flat I) (polar _),hf,hc]
    ring

def fullPrice (I : Type) [Fintype I] (s : ℕ) : ℝ :=
  bits ((s : ℝ) * (Fintype.card I : ℝ)^2)

/-- Only the calibrated product price and output restriction rule are
needed for the upper bound. The zero tensor's price is never used. -/
structure OutputLaw (H : Block I I → ℝ) (s : ℕ) : Prop where
  product : H (full I) = fullPrice I s
  mono : ∀ (F : Mat I →ₗ[ℝ] Mat I) (X : Block I I), post F X ≠ 0 → H (post F X) ≤ H X

/-- Extra input from the real supremum correlation theorem, for positive
inner product with the full three-wire tensor. -/
def FullCorrelation (H : Block I I → ℝ) : Prop :=
  ∀ Z : Block I I, 0 < dot Z (full I) →
    H (full I) - 3/2 * bits (dot Z Z * dot (full I) (full I) / dot Z (full I)^2) ≤ H Z

variable {H : Block I I → ℝ} {s : ℕ}

omit [Nonempty I] in
theorem output_upper (law : OutputLaw H s) (P : Mat I) (hp : polar P ≠ 0) :
    H (polar P) ≤ fullPrice I s := by
  rw [← output_action] at hp ⊢
  exact (law.mono _ _ hp).trans_eq law.product

omit [Nonempty I] in
theorem projected_lower (law : OutputLaw H s) (hc : FullCorrelation H)
    (Z : Block I I) {r : ℝ} (hr : 0 < r)
    (ho : dot Z (full I) = r) (hn : dot Z Z = r) :
    fullPrice I s - 3/2 * bits ((Fintype.card I : ℝ)^2 / r) ≤ H Z := by
  have h := hc Z (ho.symm ▸ hr)
  have hm : dot (full I) (full I) = (Fintype.card I : ℝ)^2 := by
    rw [pow_two]
    exact canonical_norm I I
  rw [law.product,hm,hn,ho, show r * (Fintype.card I : ℝ)^2 / r^2 =
      (Fintype.card I : ℝ)^2 / r by field_simp; ring] at h
  exact h

/-- Instantiate H with the real supremum. The spanning proof for a
single system is independent of this theorem. -/
theorem identity_interval (law : OutputLaw H s) (hc : FullCorrelation H) :
    fullPrice I s - 3/2 * bits ((Fintype.card I : ℝ)^2 / symDim I) ≤ H (polar 1) ∧
    H (polar 1) ≤ fullPrice I s := by
  have hr : 0 < symDim I := by unfold symDim; positivity
  obtain ⟨ho,hn⟩ := full_overlap (I := I)
  have hp : 0 < dot (polar 1) (full I) := ho.symm ▸ hr
  exact ⟨projected_lower law hc _ hr ho hn, output_upper law _ (nonzero_of_pair hp)⟩

omit [Nonempty I] in
theorem centered_interval (law : OutputLaw H s) (hc : FullCorrelation H)
    (hd : 3 ≤ Fintype.card I) :
    fullPrice I s - 3/2 * bits ((Fintype.card I : ℝ)^2 / (symDim I - 1)) ≤
      H (polar (centering I)) ∧ H (polar (centering I)) ≤ fullPrice I s := by
  have h : (3 : ℝ) ≤ Fintype.card I := by exact_mod_cast hd
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hr : 0 < symDim I - 1 := by unfold symDim; nlinarith
  obtain ⟨ho,hn⟩ := centered_overlap (I := I)
  let Z := post (recover (average I)) (polar (centering I))
  have hp : 0 < dot Z (full I) := ho.symm ▸ hr
  have hz : Z ≠ 0 := nonzero_of_pair hp
  have hne : polar (centering I) ≠ 0 := by
    intro he
    apply hz
    unfold Z
    rw [he,post_zero]
  exact ⟨(projected_lower law hc Z hr ho hn).trans (law.mono _ _ hz),
    output_upper law _ hne⟩

end PLDR.Wires
