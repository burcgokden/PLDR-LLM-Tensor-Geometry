module

public import RealCore.BalancedRecovery

/- Adapted from PLDR-LLM-Tensor-Geometry (Apache-2.0). See NOTICE. -/
@[expose] public section

/-!
# Concrete projectors for polarized Gram slices

The columns of X are the output slices with the common token identity removed.
We first work in an adapted orthonormal basis, then conjugate back to the
original array. Products use the same grouping on the inputs and the output.
-/

noncomputable section
namespace PLDR.Wires
open Matrix Finset
open scoped Kronecker

variable {I K : Type}

/-- A certificate for the hypotheses of balanced_recovery on actual slices.
B acts on input two. R only combines output columns. -/
structure SliceProjector [Fintype I] [DecidableEq I]
    (X : PairMatrix I) (p : ℝ) (B : Mat I) (R T : PairMatrix I) : Prop where
  pos : 0 < p
  bound : p ≤ 1
  bal : Balanced T p
  sym : Tᵀ = T
  idem : T * T = T
  factor : T = ((1 : Mat I) ⊗ₖ B) * X * R

namespace Slices

section
variable [DecidableEq I]

/-- Each row has support on a pair and its swap, possibly coincident. -/
def mix (f g : I × I → ℝ) : PairMatrix I :=
  Matrix.of fun x y => (if x = y then f x else 0) + (if x.swap = y then g x else 0)

theorem mix_sym (f g : I × I → ℝ) (h : ∀ x, g x.swap = g x) :
    (mix f g)ᵀ = mix f g := by
  ext x y
  simp only [transpose_apply, mix, of_apply]
  have e : y.swap = x ↔ x.swap = y := by
    constructor <;> intro h' <;> rw [← h', Prod.swap_swap]
  simp only [e, eq_comm (a := y) (b := x)]
  by_cases h' : x = y
  · subst y; rfl
  by_cases h'' : x.swap = y
  · subst y; simp [h, h']
  · simp [h', h'']

variable [Fintype I]

theorem mix_apply (f g : I × I → ℝ) (M : PairMatrix I) (x y : I × I) :
    (mix f g * M) x y = f x * M x y + g x * M x.swap y := by
  simp [Matrix.mul_apply, mix, add_mul, ite_mul, sum_add_distrib]

theorem mix_mul (f g h k : I × I → ℝ) :
    mix f g * mix h k =
      mix (fun x => f x * h x + g x * k x.swap)
          (fun x => f x * k x + g x * h x.swap) := by
  ext x y
  rw [mix_apply]
  simp only [mix, of_apply, Prod.swap_swap]
  split_ifs <;> ring

theorem mix_idem (f g : I × I → ℝ)
    (hf : ∀ x, f x * f x + g x * g x.swap = f x)
    (hg : ∀ x, f x * g x + g x * f x.swap = g x) :
    mix f g * mix f g = mix f g := by
  rw [mix_mul]
  simp_rw [hf, hg]

/-- The adjoint of the output map first applies the right projection, then
symmetrizes. The factor P below acts on the column index of a slice. -/
theorem polar_eq (P : Mat I) (hp : Pᵀ = P) :
    blockSlices (polar P) =
    mix (fun _ => 1/2) (fun _ => 1/2) * ((1 : Mat I) ⊗ₖ P) := by
  ext ⟨a,b⟩ ⟨i,j⟩
  rw [mix_apply]
  have h (x y : I) : P x y = P y x := congrArg (fun M => M y x) hp
  simp only [blockSlices, polar, mid, swapped, of_apply, wire_apply, kronecker_apply,
    Matrix.one_apply, Prod.swap_prod_mk, h b j, h a j, eq_comm (a := i)]
  split_ifs <;> ring

omit [Fintype I] in
theorem polar_diag (a : I → ℝ) :
    blockSlices (polar (diagonal a)) =
      mix (fun x => a x.2 / 2) (fun x => a x.1 / 2) := by
  ext ⟨u,v⟩ ⟨i,j⟩
  simp only [blockSlices, polar, mid, swapped, of_apply, wire_apply,
    diagonal_apply, mix, Prod.mk.injEq, Prod.swap_prod_mk, ← ite_and]
  by_cases hi : i = u <;> by_cases hj : j = v <;>
    by_cases hi' : i = v <;> by_cases hj' : j = u <;>
    simp_all [eq_comm, add_div]

theorem left_scale (b : I → ℝ) (f g : I × I → ℝ) :
    ((1 : Mat I) ⊗ₖ diagonal b) * mix f g =
    mix (fun x => b x.2 * f x) (fun x => b x.2 * g x) := by
  have e : ((1 : Mat I) ⊗ₖ diagonal b) = diagonal (fun x : I × I => b x.2) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp
  ext x y
  rw [e, diagonal_mul]
  simp [mix, mul_add, mul_ite]

end

end Slices

open Slices
variable [Fintype I] [DecidableEq I]

/-- The actual uncentered array is the orthogonal symmetrizer. -/
theorem polar_projector [Nonempty I] :
    let d : ℝ := Fintype.card I
    let X := blockSlices (polar (1 : Mat I))
    SliceProjector X ((d*(d+1)/2)/d^2) 1 1 X := by
  intro d X
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos (α := I)
  have hd0 : 0 < d := by linarith
  have e : X = mix (fun _ => 1/2) (fun _ => 1/2) := by
    dsimp [X]
    rw [polar_eq _ transpose_one, one_kronecker_one, Matrix.mul_one]
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < d^2)).mpr ?_,
    symmetric_balance X d rfl hd0 ?_, ?_, ?_, ?_⟩
  · nlinarith
  · intro i j l
    rw [e]
    by_cases hj : j = l
    · subst l; by_cases hi : i = j <;> simp [mix, hi, Ne.symm]
    · by_cases hi : i = j <;> simp [mix, hj, hi, Ne.symm]
  · rw [e]; exact mix_sym _ _ (fun _ => rfl)
  · rw [e]; apply mix_idem <;> intro <;> norm_num
  · rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

namespace Slices


/- The distinguished coordinate is none. The two entries below describe
the projector on each mixed pair, and give the symmetric projector on the
ordinary pairs. -/
def projDiag (t : ℝ) : Option K × Option K → ℝ
  | (none,none) => 0
  | (none,some _) => 1/(1+t^2)
  | (some _,none) => t^2/(1+t^2)
  | (some _,some _) => 1/2

def projSwap (t : ℝ) : Option K × Option K → ℝ
  | (none,none) => 0
  | (some _,some _) => 1/2
  | _ => t/(1+t^2)

def scale (t : ℝ) : Option K → ℝ
  | none => t
  | some _ => 1

/-- R in adapted coordinates. On a mixed pair (α,β) it returns
(2(α+tβ)/(1+t²), 0). -/
def colDiag (t : ℝ) : Option K × Option K → ℝ
  | (some _,some _) => 1
  | (none,some _) => 2/(1+t^2)
  | _ => 0

def colSwap (t : ℝ) : Option K × Option K → ℝ
  | (none,some _) => 2*t/(1+t^2)
  | _ => 0

variable [DecidableEq K]
def adaptedT (K : Type) [DecidableEq K] (t : ℝ) : PairMatrix (Option K) :=
  mix (projDiag t) (projSwap t)

def adaptedR (K : Type) [DecidableEq K] (t : ℝ) : PairMatrix (Option K) :=
  mix (colDiag t) (colSwap t)

variable [Fintype K]

theorem adapted_projector (t d : ℝ) (hd : d = Fintype.card K + (1:ℝ)) (h3 : 3 ≤ d)
    (ht : t^2 = (d+2)/(d-2)) :
    SliceProjector (blockSlices (polar (diagonal (scale 0) : Mat (Option K))))
      ((d*(d+1)/2-1)/d^2) (diagonal (scale t)) (adaptedR K t) (adaptedT K t) := by
  have hd0 : 0 < d := by linarith
  have h2 : 0 < d-2 := by linarith
  have den : 0 < 1+t^2 := by positivity
  have hA : 1/(1+t^2) = (d-2)/(2*d) := by rw [ht]; field_simp; ring_nf
  have hB : t^2/(1+t^2) = (d+2)/(2*d) := by
    rw [← mul_one_div, hA, ht]; field_simp
  refine ⟨div_pos (by nlinarith) (by positivity), (div_le_iff₀ (by positivity : 0 < d^2)).mpr
    (by nlinarith), centered_balance _ d hd h3 ?_, ?_, ?_, ?_⟩
  · intro i j l
    by_cases h : j = l
    · subst l
      cases i <;> cases j <;>
        simp [adaptedT, mix, projDiag, projSwap, diagonalWeight, hA, hB, eq_comm]
    · have f : ¬ (j = i ∧ i = l) := fun a => h (a.1.trans a.2)
      simp [adaptedT, mix, h, f]
  · apply mix_sym
    rintro ⟨i,j⟩
    cases i <;> cases j <;> rfl
  · apply mix_idem <;> rintro ⟨i,j⟩ <;> cases i <;> cases j <;>
      simp only [projDiag, projSwap, Prod.swap_prod_mk] <;> field_simp <;> ring_nf
  · unfold adaptedT adaptedR
    rw [polar_diag, left_scale, mix_mul]
    apply congrArg₂ mix <;> funext ⟨i,j⟩ <;> cases i <;> cases j <;>
      simp only [projDiag, projSwap, colDiag, colSwap, scale, Prod.swap_prod_mk] <;> ring

/-- Complete the centered frame with the normalized constant vector. -/
def basis (K : Type) [Fintype K] [DecidableEq K] : Mat (Option K) :=
  Matrix.of fun i j => match j with
  | none => 1 / rootDim K
  | some a => frame K i a

theorem basis_orthogonal (K : Type) [Fintype K] [DecidableEq K] :
    basis K * (basis K)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  have h : ∑ a, frame K i a * frame K j a = centering (Option K) i j := by
    simpa only [Matrix.mul_apply, transpose_apply] using
      congrArg (fun M => M i j) (frame_projection K)
  simp only [basis, of_apply, transpose_apply, h, ← pow_two, (constants K).1,
    centering, Fintype.card_option, Nat.cast_add, Nat.cast_one, Matrix.one_apply]
  ring

theorem basis_center (K : Type) [Fintype K] [DecidableEq K] :
    basis K * diagonal (scale 0) * (basis K)ᵀ = centering (Option K) := by
  rw [← frame_projection]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp [basis, scale, mul_diagonal]
  rfl


section
variable {U : Mat I}

/-- Express both feature indices and both output indices in the original basis. -/
def rotate (U : Mat I) (T : PairMatrix I) : PairMatrix I :=
  (U ⊗ₖ U) * T * (U ⊗ₖ U)ᵀ

theorem kron_left (hu : U * Uᵀ = 1) : (U ⊗ₖ U)ᵀ * (U ⊗ₖ U) = 1 := by
  have e : (U ⊗ₖ U)ᵀ = Uᵀ ⊗ₖ Uᵀ := rfl
  rw [e, ← mul_kronecker_mul, mul_eq_one_comm.mp hu, one_kronecker_one]

theorem rotate_mul (hu : U * Uᵀ = 1) (T R : PairMatrix I) :
    rotate U (T * R) = rotate U T * rotate U R := by
  unfold rotate
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U ⊗ₖ U)ᵀ (U ⊗ₖ U), kron_left hu, Matrix.one_mul]

theorem rotate_second (hu : U * Uᵀ = 1) (B : Mat I) :
    rotate U ((1 : Mat I) ⊗ₖ B) = (1 : Mat I) ⊗ₖ (U * B * Uᵀ) := by
  unfold rotate
  have e : (U ⊗ₖ U)ᵀ = Uᵀ ⊗ₖ Uᵀ := rfl
  rw [e, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hu]

/-- The symmetrizer commutes with the simultaneous change of basis. -/
theorem commute_swap (U : Mat I) :
    let S : PairMatrix I := mix (fun _ => 1/2) (fun _ => 1/2)
    (U ⊗ₖ U) * S = S * (U ⊗ₖ U) := by
  intro S
  have h : Sᵀ = S := mix_sym _ _ (fun _ => rfl)
  ext ⟨a,b⟩ ⟨i,j⟩
  let x := (a,b)
  let y := (i,j)
  have e : ((U ⊗ₖ U) * S) x y = (S * (Uᵀ ⊗ₖ Uᵀ)) y x := by
    change ((U ⊗ₖ U) * S)ᵀ y x = _
    rw [transpose_mul, h]
    rfl
  rw [e, mix_apply, mix_apply]
  simp only [x, y, kronecker_apply, transpose_apply, Prod.swap_prod_mk]
  ring

theorem rotate_polar (hu : U * Uᵀ = 1) (P : Mat I) (hp : Pᵀ = P) :
    rotate U (blockSlices (polar P)) = blockSlices (polar (U * P * Uᵀ)) := by
  have e : (U * P * Uᵀ)ᵀ = U * P * Uᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hp, Matrix.mul_assoc]
  rw [polar_eq _ hp, polar_eq _ e, rotate_mul hu, rotate_second hu]
  have h : rotate U (mix (fun _ => 1/2) (fun _ => 1/2)) =
      mix (fun _ => 1/2) (fun _ => 1/2) := by
    unfold rotate
    rw [commute_swap, Matrix.mul_assoc, mul_eq_one_comm.mp (kron_left hu), Matrix.mul_one]
  rw [h]

/-- Orthogonality contracts the first two copies of U in the partial trace.
The remaining contraction conjugates the scalar marginal on input two. -/
theorem rotate_balance (hu : U * Uᵀ = 1) {T : PairMatrix I} {p : ℝ}
    (bal : Balanced T p) : Balanced (rotate U T) p := by
  intro j l
  have inner (a b c e : I) :
      ∑ i, (U ⊗ₖ U) (i,j) (a,b) * T (a,b) (c,e) * (U ⊗ₖ U)ᵀ (c,e) (i,l) =
        if a = c then U j b * T (a,b) (c,e) * U l e else 0 := by
    have eq : ∑ i, U i a * U i c = if a = c then 1 else 0 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
        congrArg (fun M => M a c) (mul_eq_one_comm.mp hu)
    calc
      _ = (∑ i, U i a * U i c) * (U j b * T (a,b) (c,e) * U l e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [kronecker_apply, transpose_apply]
        ring
      _ = _ := by rw [eq]; split <;> simp
  have expand (i : I) :
      rotate U T (i,j) (i,l) =
        ∑ x, ∑ y, (U ⊗ₖ U) (i,j) x * T x y * (U ⊗ₖ U)ᵀ y (i,l) := by
    simp only [rotate, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have reorder (f : I → I × I → I × I → ℝ) :
      (∑ i, ∑ x, ∑ y, f i x y) = ∑ x, ∑ y, ∑ i, f i x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp_rw [expand]
  rw [reorder]
  simp only [Fintype.sum_prod_type, inner, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have block (b e : I) :
      ∑ a, U j b * T (a,b) (a,e) * U l e =
        U j b * (if b = e then Fintype.card I * p else 0) * U l e := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, bal b e]
  rw [Finset.sum_comm]
  have collapse (b : I) : (∑ a, ∑ e, U j b * T (a,b) (a,e) * U l e) =
      U j b * (Fintype.card I * p) * U l b := by
    rw [Finset.sum_comm]
    simp [block, mul_ite, ite_mul]
  simp_rw [collapse]
  have out : ∑ b, U j b * U l b = if j = l then 1 else 0 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using
      congrArg (fun M => M j l) hu
  simp_rw [mul_right_comm (U j _) (Fintype.card I * p)]
  rw [← Finset.sum_mul, out]
  split <;> simp

end


/-- Transport the factorization as well as the projector. -/
theorem rotate_projector {X R T : PairMatrix I} {B U : Mat I} {p : ℝ}
    (h : SliceProjector X p B R T) (hu : U * Uᵀ = 1) :
    SliceProjector (rotate U X) p (U * B * Uᵀ) (rotate U R) (rotate U T) := by
  refine ⟨h.pos, h.bound, rotate_balance hu h.bal, ?_, ?_, ?_⟩
  · unfold rotate
    rw [transpose_mul, transpose_mul, transpose_transpose, h.sym, Matrix.mul_assoc]
  · rw [← rotate_mul hu, h.idem]
  · rw [h.factor, rotate_mul hu, rotate_mul hu, rotate_second hu]

end Slices

variable [Fintype K] [DecidableEq K]

/-- The centered array in original coordinates, including the basis change,
both local maps in the factorization, and the full partial trace. -/
theorem centered_projector (h3 : 3 ≤ Fintype.card (Option K)) :
    let d : ℝ := Fintype.card (Option K)
    let t := Real.sqrt ((d+2)/(d-2))
    let U := basis K
    SliceProjector (blockSlices (polar (centering (Option K)))) ((d*(d+1)/2-1)/d^2)
      (U * diagonal (scale t) * Uᵀ) (rotate U (adaptedR K t)) (rotate U (adaptedT K t)) := by
  intro d t U
  have hd : d = Fintype.card K + (1:ℝ) := by simp [d]
  have hd3 : 3 ≤ d := by dsimp [d]; exact_mod_cast h3
  have ht : t^2 = (d+2)/(d-2) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have cert := rotate_projector (adapted_projector t d hd hd3 ht) (basis_orthogonal K)
  rw [rotate_polar (basis_orthogonal K) _ (diagonal_transpose _), basis_center] at cert
  exact cert

namespace Slices

omit [DecidableEq I] [DecidableEq K] in
theorem regroup_mul (A B : PairMatrix I) (C D : PairMatrix K) :
    regroup (A * B) (C * D) = regroup A C * regroup B D := by
  let e := Equiv.prodProdProdComm I K I K
  change ((A * B) ⊗ₖ (C * D)).submatrix e e =
    (A ⊗ₖ C).submatrix e e * (B ⊗ₖ D).submatrix e e
  rw [submatrix_mul_equiv, mul_kronecker_mul]

omit [Fintype I] [Fintype K] in
theorem regroup_second (B : Mat I) (D : Mat K) :
    regroup ((1 : Mat I) ⊗ₖ B) ((1 : Mat K) ⊗ₖ D) =
      (1 : Mat (I × K)) ⊗ₖ (B ⊗ₖ D) := by
  ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨a,c⟩,⟨b,e⟩⟩
  simp only [regroup, of_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end Slices

/-- Keep the second action and the column map under tensor products. -/
theorem regroup_projectors {X R T : PairMatrix I} {Y S V : PairMatrix K}
    {B : Mat I} {D : Mat K} {p q : ℝ}
    (h : SliceProjector X p B R T) (k : SliceProjector Y q D S V) :
    SliceProjector (regroup X Y) (p*q) (B ⊗ₖ D) (regroup R S) (regroup T V) := by
  refine ⟨mul_pos h.pos k.pos, ((mul_le_of_le_one_left k.pos.le h.bound).trans k.bound),
    balanced_product h.bal k.bal, ?_, ?_, ?_⟩
  · change regroup Tᵀ Vᵀ = _
    rw [h.sym, k.sym]
  · rw [← regroup_mul, h.idem, k.idem]
  · rw [h.factor, k.factor, regroup_mul, regroup_mul, regroup_second]

/-- Signed changes on the first input, a single B on the second input and an
output map. The selector has the covering bound, not necessarily minimum size. -/
def FeatureRecovery (X : PairMatrix I) (p : ℝ) (B : Mat I) : Prop :=
  ∃ s : List (Signed I), s.length = ⌈(1 + Real.log (Fintype.card (I × I))) / p⌉₊ ∧
    ∃ L : Matrix (I × I) (Fin s.length × (I × I)) ℝ,
      (selectFirst (firstAction ∘ s.get) ⊗ₖ B) * attachWire (Fin s.length) X * Lᵀ =
        blockSlices (full I)

theorem recover_certificate [Nonempty I] {X R T : PairMatrix I} {p : ℝ} {B : Mat I}
    (h : SliceProjector X p B R T) : FeatureRecovery X p B :=
  balanced_recovery h.pos h.bound h.bal h.sym h.idem X B R h.factor

/-- Two copies of either actual feature array with no projector, span or
factorization hypothesis. The output pairs are regrouped within their site. -/
theorem polar_two_copies (h3 : 3 ≤ Fintype.card (Option K)) (centered : Bool) :
    let d : ℝ := Fintype.card (Option K)
    let p := (d*(d+1)/2 - (if centered then 1 else 0))/d^2
    let P : Mat (Option K) := if centered then centering (Option K) else 1
    let X := blockSlices (polar P)
    ∃ B, FeatureRecovery (regroup X X) (p*p) (B ⊗ₖ B) := by
  cases centered
  · simp only [Bool.false_eq_true, ite_false, sub_zero]
    have h := polar_projector (I := Option K)
    exact ⟨_, recover_certificate (regroup_projectors h h)⟩
  · simp only [ite_true]
    have h := centered_projector h3
    exact ⟨_, recover_certificate (regroup_projectors h h)⟩


namespace Slices

/-- Apply a single relabeling of a feature alphabet at every occurrence. -/
def relabel (e : K ≃ I) (X : PairMatrix I) : PairMatrix K :=
  X.submatrix (e.prodCongr e) (e.prodCongr e)

theorem relabel_projector {X R T : PairMatrix I} {B : Mat I} {p : ℝ}
    (h : SliceProjector X p B R T) (e : K ≃ I) :
    SliceProjector (relabel e X) p (B.submatrix e e) (relabel e R) (relabel e T) := by
  refine ⟨h.pos, h.bound, ?_, ?_, ?_, ?_⟩
  · intro j l
    change (∑ i, T (e i,e j) (e i,e l)) = _
    rw [Equiv.sum_comp e (fun a => T (a,e j) (a,e l)), h.bal, Fintype.card_congr e]
    simp
  · rw [relabel, transpose_submatrix, h.sym]
  · rw [relabel, submatrix_mul_equiv, h.idem]
  · have a : (1 : Mat K) ⊗ₖ B.submatrix e e = relabel e ((1 : Mat I) ⊗ₖ B) := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp [relabel, Matrix.one_apply]
    rw [a, h.factor]
    unfold relabel
    rw [submatrix_mul_equiv, submatrix_mul_equiv]

/-- Group N feature letters at each site. Entries are the products of the
single-copy coefficients in the original coordinates. -/
def power (X : PairMatrix I) (N : ℕ) : PairMatrix (Fin N → I) :=
  Matrix.of fun x y => ∏ i, X (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- Tensor the same map on input two independently of the selector. -/
def secondPower (B : Mat I) (N : ℕ) : Mat (Fin N → I) :=
  Matrix.of fun x y => ∏ i, B (x i) (y i)

theorem power_projector {X R T : PairMatrix I} {B : Mat I} {p : ℝ}
    (h : SliceProjector X p B R T) (N : ℕ) :
    SliceProjector (power X N) (p^N) (secondPower B N) (power R N) (power T N) := by
  induction N with
  | zero =>
    have a (Z : PairMatrix I) : power Z 0 = 1 := by
      ext x y
      simp [power, Matrix.one_apply, Subsingleton.elim x y]
    have b : secondPower B 0 = 1 := by
      ext x y
      simp [secondPower, Matrix.one_apply, Subsingleton.elim x y]
    rw [a, a, a, b, pow_zero]
    refine ⟨one_pos, le_rfl, ?_, transpose_one, Matrix.one_mul _, ?_⟩
    · intro j l
      simp [Subsingleton.elim j l, Matrix.one_apply]
    · rw [one_kronecker_one, Matrix.one_mul, Matrix.one_mul]
  | succ n ih =>
    let e : (Fin (n+1) → I) ≃ I × (Fin n → I) :=
      (Fin.consEquiv (n := n) (fun _ => I)).symm
    have a (Z : PairMatrix I) :
        power Z (n+1) = relabel e (regroup Z (power Z n)) := by
      ext x y
      simp only [power, of_apply, Fin.prod_univ_succ]
      rfl
    have b : secondPower B (n+1) = (B ⊗ₖ secondPower B n).submatrix e e := by
      ext x y
      simp only [secondPower, of_apply, Fin.prod_univ_succ]
      rfl
    rw [a, a, a, b, pow_succ']
    exact relabel_projector (regroup_projectors h ih) e

end Slices

/-- Every positive copy count of either polarized Gram admits exact feature
recovery at the covering bound. The single input-two action is a tensor power. -/
theorem polar_recovery (h3 : 3 ≤ Fintype.card (Option K)) (centered : Bool) :
    let d : ℝ := Fintype.card (Option K)
    let p := (d*(d+1)/2 - (if centered then 1 else 0))/d^2
    let P : Mat (Option K) := if centered then centering (Option K) else 1
    let X := blockSlices (polar P)
    ∃ B, ∀ N : ℕ, FeatureRecovery (power X N) (p^N) (secondPower B N) := by
  cases centered
  · simp only [Bool.false_eq_true, ite_false, sub_zero]
    exact ⟨1, fun N => recover_certificate (power_projector (polar_projector (I := Option K)) N)⟩
  · simp only [ite_true]
    exact ⟨_, fun N => recover_certificate (power_projector (centered_projector h3) N)⟩

end PLDR.Wires
