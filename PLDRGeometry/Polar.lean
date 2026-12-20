module

public import PLDRGeometry.Wires

@[expose] public section

/-! The symmetric polarization of the Gram calculation. All inner products
below are for one token block. The common replication factor s cancels
out of the squared cosine. -/
noncomputable section
open Finset Matrix
namespace PLDR.Wires
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

def swapped (P : Matrix I I ℝ) : Block I I :=
  fun a i => Matrix.of fun j b => if i = b then P j a else 0
def mid (X Y : Block I I) := fun a i =>
  Matrix.of fun j b => (X a i j b + Y a i j b) / 2

theorem wire_norm (P : Matrix I I ℝ) :
    dot (wire P : Block I I) (wire P) = Fintype.card I * (P * Pᵀ).trace := by
  simp [dot,wire,ite_mul,mul_ite,apply_ite Matrix.trace, apply_ite Matrix.transpose]

theorem swapped_norm (P : Matrix I I ℝ) :
    dot (swapped P) (swapped P) = Fintype.card I * (P * Pᵀ).trace := by
  simp only [dot_entries,swapped,Matrix.of_apply,ite_mul,mul_ite,zero_mul,mul_zero]
  simp
  rw [← Finset.mul_sum, sum_comm]
  simp [trace,Matrix.mul_apply]

theorem wire_overlap (P : Matrix I I ℝ) :
    dot (wire P : Block I I) (swapped P) = (P * Pᵀ).trace := by
  have entry (a i j b : I) : wire P a i j b = if i = a then P j b else 0 := by
    by_cases h : i = a <;> simp [wire,h]
  simp only [dot_entries,entry,swapped,Matrix.of_apply]
  simp [ite_mul,mul_ite]
  rw [sum_comm]
  simp [trace, Matrix.mul_apply]

omit [DecidableEq I] in
theorem projector_mass (J : Matrix I K ℝ) (hj : Jᵀ * J = 1) :
    ((J * Jᵀ) * (J * Jᵀ)ᵀ).trace = (Fintype.card K : ℝ) := by
  rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc J Jᵀ J, hj, Matrix.mul_one, Matrix.trace_mul_comm, hj, trace_one]

omit [DecidableEq I] in
theorem mid_dot (X Y Z : Block I I) :
    dot (mid X Y) Z = (dot X Z + dot Y Z) / 2 := by
  simp only [dot_entries,mid, Matrix.of_apply,div_mul_eq_mul_div,add_mul,
    sum_add_distrib, ← sum_div]

theorem overlap (J : Matrix I K ℝ) (hj : Jᵀ * J = 1) :
    let P := J * Jᵀ
    let B : Block I I := wire P
    let Z := mid B (swapped P)
    dot B B = (Fintype.card I : ℝ) * Fintype.card K ∧
    dot Z B = ((Fintype.card I : ℝ) + 1) * Fintype.card K / 2 ∧
    dot Z Z = dot Z B := by
  dsimp only
  simp only [mid_dot, dot_sym (swapped _) (wire _), dot_sym (wire _) (mid _ _),
    dot_sym (swapped _) (mid _ _), wire_norm,swapped_norm,wire_overlap,projector_mass J hj]
  constructor
  · trivial
  constructor <;> ring


omit [DecidableEq K] [DecidableEq I] in
/-- A positive overlap implies a positive squared norm. -/
theorem dot_pos {X Y : Block I K} (h : 0 < dot X Y) : 0 < dot X X := by
  by_contra! hn
  have he : dot X X = 0 := le_antisymm hn (dot_nonneg X)
  have nz := nonzero_of_pair h
  simp only [dot_entries, ← pow_two] at he
  apply nz
  funext a i
  ext j b
  change X a i j b = 0
  have red {A : Type} [Fintype A] {f : A → ℝ} (ha : ∀ a, 0 ≤ f a)
      (hs : ∑ a, f a = 0) (u : A) : f u = 0 :=
    le_antisymm ((single_le_sum (fun a _ => ha a) (mem_univ u)).trans_eq hs) (ha u)
  have ha := red (by intros; positivity) he a
  have hi := red (by intros; positivity) ha i
  have hj := red (by intros; positivity) hi j
  exact sq_eq_zero_iff.mp (red (fun _ => _root_.sq_nonneg _) hj b)

/-- The two transfer rules are the external mathematical inputs: the
real correlation theorem for the canonical wire product and the
direct-sum price bound at three equilateral sites. The swap requirement
is only for independent wires of the same dimensions. -/
structure Equilateral (I : Type) [DecidableEq I] [Fintype I] (base : ℝ)
    extends Prices I base 1 where
  corr : ∀ {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (V : Block I M),
    0 < dot V (wire 1) →
    H M (wire 1) - (3/2) * bits
      (dot V V * dot (wire (1 : Matrix M M ℝ) : Block I M) (wire 1) /
        dot V (wire 1)^2) ≤ H M V
  midpoint : ∀ X Y : Block I I, X ≠ 0 → Y ≠ 0 → mid X Y ≠ 0 →
    H I (mid X Y) ≤ max (H I X) (H I Y) + 3/2
  swap_product : ∀ {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (J : Matrix I M ℝ), Jᵀ * J = 1 →
    H I (swapped (J * Jᵀ)) = H I (wire (J * Jᵀ))

theorem canonical_norm (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] :
    dot (wire (1 : Matrix K K ℝ) : Block I K) (wire 1) =
      (Fintype.card I : ℝ) * Fintype.card K := by
  simp [dot,wire,mul_ite,apply_ite Matrix.trace,apply_ite Matrix.transpose]

variable [Nonempty I] [Nonempty K]

/-- A general projector estimate. Only the fixed-sum size, local-map, calibrated product
and correlation rules are parameters. The overlap and compression are proved. -/
theorem polar_bounds {s : ℝ} (hs : 0 < s)
    (p : Equilateral I (bits s + bits (Fintype.card I)))
    (J : Matrix I K ℝ) (hj : Jᵀ * J = 1) :
    let d : ℝ := Fintype.card I
    let w := bits (s*d*Fintype.card K)
    let Z := mid (wire (J * Jᵀ)) (swapped (J * Jᵀ))
    w - 3/2 * bits (2*d/(d+1)) ≤ p.H I Z ∧ p.H I Z ≤ w + 3/2 := by
  let d : ℝ := Fintype.card I
  let k : ℝ := Fintype.card K
  let P := J * Jᵀ
  let B : Block I I := wire P
  let B' := swapped P
  let Z := mid B B'
  let W : Block I K := wire 1
  let V := act Jᵀ Z
  have hd : 0 < d := by unfold d; positivity
  have hk : 0 < k := by unfold k; positivity
  have hjw : act J W = B := by unfold W B P; rw [act_wire,Matrix.mul_one]
  have hw : p.H K W = bits (s*d*k) := by
    unfold W
    rw [p.product]
    change bits s + bits d + 1 * bits k = _
    unfold bits
    rw [Real.logb_mul (by positivity) hk.ne', Real.logb_mul hs.ne' hd.ne', one_mul]
  have hb : p.H I B = bits (s*d*k) := by
    rw [← hjw,isometric_price p.toPrices J hj W wire_ne,hw]
  obtain ⟨hB, hZ, hZZ⟩ := overlap J hj
  have hpos : 0 < dot Z B := hZ.symm ▸ (show 0 < (d+1)*k/2 by positivity)
  have hv : dot V W = (d+1)*k/2 := by
    unfold V
    rw [adjoint_act,hjw]; exact hZ
  have hvp : 0 < dot V W := hv.symm ▸ (show 0 < (d+1)*k/2 by positivity)
  constructor
  · have hvv := dot_pos hvp
    have hcap : dot V V ≤ (d+1)*k/2 :=
      (projection_contracts J hj Z).trans_eq (hZZ.trans hZ)
    have hw2 : dot W W = d*k := canonical_norm I K
    have hlog : bits (dot V V * dot W W / dot V W ^ 2) ≤ bits (2*d/(d+1)) := by
      rw [hw2,hv]
      apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mpr
      calc
        _ ≤ ((d+1)*k/2) * (d*k) / ((d+1)*k/2)^2 := by gcongr
        _ = _ := by field_simp
    have hc := p.corr V hvp
    have hm := p.local_map Jᵀ Z (nonzero_of_pair hvp)
    change p.H K V ≤ p.H I Z at hm
    change p.H K W - 3/2 * bits (dot V V * dot W W / dot V W ^ 2) ≤ p.H K V at hc
    rw [hw] at hc
    change bits (s*d*k) - 3/2 * bits (2*d/(d+1)) ≤ p.H I Z
    linarith only [hc,hlog,hm]
  · have hn : B ≠ 0 := nonzero_of_pair (Y := B) (by
      exact hB.symm ▸ (show 0 < d*k by positivity))
    have hn' : B' ≠ 0 := nonzero_of_pair (Y := B) (by
      rw [dot_sym]; unfold B B' P
      rw [wire_overlap,projector_mass J hj]; exact hk)
    have hm := p.midpoint B B' hn hn' (nonzero_of_pair hpos)
    have hb' : p.H I B' = p.H I B := p.swap_product J hj
    rw [hb', max_self,hb] at hm
    exact hm

end PLDR.Wires
