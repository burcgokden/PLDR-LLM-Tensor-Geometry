module
public import Mathlib

@[expose] public section
noncomputable section
open Matrix Finset Filter Topology

namespace PLGACompression
/-- Logarithm in base two. -/
def bits := Real.logb 2

/-- Length-n words over the given alphabet. -/
abbrev Word (A : Type) (n : ℕ) := Fin n → A
variable {A : Type} [Fintype A]

/-- A probability distribution on a finite alphabet, allowing zero masses. -/
structure Source (A : Type) [Fintype A] where
  p : A → ℝ
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Source
variable (P : Source A)

/-- Shannon entropy in bits, with a zero contribution from each zero mass. -/
def entropy := ∑ a, P.p a * (-bits (P.p a))
/-- Product probability of a word. -/
def prob {n : ℕ} (x : Word A n) := ∏ i, P.p (x i)
end Source
variable {T D V I J K : Type} [Fintype T] [Fintype D] [Fintype V] [Fintype I] [Fintype K] [Fintype J]
/-- A maximal-mass subset at budget b, with ties allowed on its boundary. -/
def Leading (p : I → ℝ) (b : ℕ) (s : Finset I) : Prop :=
  s.card = min b (Fintype.card I) ∧ (∀ i ∈ s, ∀ j ∉ s, p j ≤ p i)

/-- Squared Frobenius norm, summed over all entries. -/
def mass (A : Matrix I J ℝ) := ∑ j, ∑ i, (A i j)^2

/-- Linear maps factoring through a space of dimension at most b. -/
def Factors (B : Matrix K I ℝ) (b : ℕ) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ b ∧
    ∃ (X : Matrix K J ℝ) (Y : Matrix J I ℝ), B = X * Y

/-- Kronecker power indexed by words. -/
def copies (A : Matrix K I ℝ) (n : ℕ) : Matrix (Word K n) (Word I n) ℝ :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

variable [DecidableEq T] [DecidableEq D] [DecidableEq V] [DecidableEq I]
/-- An orthonormal diagonalization of the column Gram matrix, giving squared singular values. -/
structure Spectrum (A : Matrix K I ℝ) (U : Matrix I I ℝ) (v : I → ℝ) : Prop where
  right : U * Uᵀ = 1
  left : Uᵀ * U = 1
  gram : (A*U)ᵀ * (A*U) = diagonal v

/-- The leading mass is attained by an output factorization and bounds every competing factorization. -/
def Optimizes (A : Matrix K I ℝ) (p : I → ℝ) (b : ℕ) : Prop :=
  ∃ s : Finset I, Leading p b s ∧
    (∃ (X : Matrix I (↥s) ℝ) (Y : Matrix (↥s) I ℝ),
      mass (A - A * X * Y) / mass A = 1 - ∑ i ∈ s, p i) ∧
    ∀ B : Matrix K I ℝ, Factors B b →
      1 - ∑ i ∈ s, p i ≤ mass (A-B) / mass A

/-- Achievability of rate R in bits per copy and vanishing retained mass at every strictly smaller rate. -/
def Codes (A : Matrix K I ℝ) (R : ℝ) : Prop :=
  (∃ (b : ℕ → ℕ) (B : (n : ℕ) → Matrix (Word K n) (Word I n) ℝ),
    (∀ n, Factors (B n) (b n)) ∧ Tendsto (fun n => bits (b n) / n) atTop (𝓝 R) ∧
    Tendsto (fun n => mass (copies A n - B n) / mass (copies A n)) atTop (𝓝 0)) ∧
  ∀ (b : ℕ → ℕ) (B : (n : ℕ) → Matrix (Word K n) (Word I n) ℝ),
    (∀ n, Factors (B n) (b n)) → ∀ r < R, (∀ᶠ n in atTop, bits (b n) ≤ n * r) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1 - ε < mass (copies A n - B n) / mass (copies A n)

/-- Matrix of M ↦ sym M - ⟪M,E⟫ E with E the all-ones matrix divided by d. -/
def projector (D : Type) [Fintype D] [DecidableEq D] :
    Matrix (D × D) (D × D) ℝ :=
  Matrix.of fun (i,j) (x,y) =>
    ((if (i,j) = (x,y) then 1 else 0) + (if (j,i) = (x,y) then 1 else 0)) / (1+1) -
      1 / (Fintype.card D : ℝ)^2

/-- Columns are Frobenius orthonormal coordinates for the centered symmetric subspace. -/
def Centered (P : Matrix (D × D) V ℝ) :=
  Pᵀ * P = 1 ∧ P * Pᵀ = projector D

/-- Token contraction expressed in the specified matrix coordinates. -/
def contraction (T : Type) [DecidableEq T] (P : Matrix (D × D) V ℝ) :
    Matrix ((T × D) × (T × D)) V ℝ :=
  Matrix.of fun ((t,x),(u,y)) v => if t = u then P (x,y) v else 0

/-- Coefficients of J Π(XᵀY) with outputs indexing columns, using a common logit scale. -/
def response (T : Type) [DecidableEq T] (P : Matrix (D × D) V ℝ)
    (J : Matrix I V ℝ) := contraction T P * Jᵀ

variable {P : Matrix (D × D) V ℝ} {J : Matrix I V ℝ}

omit [DecidableEq I] [DecidableEq D] [DecidableEq V] [Fintype I] in
theorem evaluate (P : Matrix (D × D) V ℝ) (J : Matrix I V ℝ) (X Y : Matrix T D ℝ) (i : I) :
    (∑ z : ((T × D) × (T × D)), X z.1.1 z.1.2 * Y z.2.1 z.2.2 * response T P J z i) =
      ∑ v, J i v * ∑ a, (Xᵀ * Y) a.1 a.2 * P a v := by
  sorry

omit [DecidableEq I] [Fintype I] in
theorem covariance (T : Type) [Fintype T] [DecidableEq T]
    (hP : Centered P) (J : Matrix I V ℝ) :
    (response T P J)ᵀ * response T P J = (Fintype.card T : ℝ) • (J*Jᵀ) := by
  sorry

omit [DecidableEq I] in
theorem direction (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (hP : Centered P) (hJ : 0 < mass J)
    (W : Matrix V (Fin 1) ℝ) (hw : Wᵀ * W = 1) :
    mass (response T P J - response T P (J * W * Wᵀ)) / mass (response T P J) =
      1 - mass (J * W) / mass J := by
  sorry

theorem spectrum_and_rate (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (hP : Centered P) (hJ : 0 < mass J) :
    ∃ (U : Matrix I I ℝ) (v : I → ℝ) (p : Source I),
      Spectrum Jᵀ U v ∧
      Spectrum (response T P J) U (fun i => Fintype.card T * v i) ∧
      (∀ i, p.p i = v i / mass J) ∧
      (∀ b, Optimizes (response T P J) p.p b) ∧
      (∀ n b, Optimizes (copies (response T P J) n) p.prob b) ∧
      Codes (response T P J) p.entropy := by
  sorry

end PLGACompression

end

noncomputable section
open Matrix Finset Filter Topology

namespace PLGASelection
open Matrix Finset Filter Topology
variable {I O P : Type} [Fintype I] [Fintype O] [Fintype P] [DecidableEq I]

/-- Squared Euclidean norm of an input vector. -/
def sizeSq (x : I → ℝ) := x ⬝ᵥ x

/-- Squared output norm in the given input direction. -/
def actionSq (A : Matrix O I ℝ) (x : I → ℝ) := sizeSq (A *ᵥ x)

omit [Fintype I] [DecidableEq I] in
theorem herm (A : Matrix O I ℝ) : (Aᵀ*A).IsHermitian := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_conjTranspose_mul_self A

/-- Eigenvalues of the input Gram, counted with multiplicity. -/
def eigen (A : Matrix O I ℝ) := (herm A).eigenvalues

/-- Number of input Gram eigenvalues strictly above t. -/
def above (A : Matrix O I ℝ) (t : ℝ) : ℕ := (univ.filter fun i => t < eigen A i).card

/-- Largest squared singular value of the matrix. -/
def topSq (A : Matrix O I ℝ) :=
  (insert (0:ℝ) (univ.image (eigen A))).max' (by simp)

/-- Euclidean operator norm. -/
def op (A : Matrix O I ℝ) := Real.sqrt (topSq A)
/-- Number of singular values strictly greater than the relative threshold for a nonnegative cutoff. -/
def numerical (A : Matrix O I ℝ) (τ : ℝ) := above A (τ^2 * topSq A)

theorem inverse_bound [DecidableEq O] (A : Matrix O I ℝ) {τ : ℝ} (ht : 0 < τ)
    (hr : numerical A τ < Fintype.card I) (L : Matrix I O ℝ) (hl : L * A = 1) :
    1/τ ≤ op L * op A := by
  sorry

/-- Vertical stack with one square-root weight per whole call. -/
def stack (J : P → Matrix O I ℝ) (w : P → ℝ) : Matrix (P × O) I ℝ :=
  Matrix.of fun (p,o) i => Real.sqrt (w p) * J p o i

/-- Stack containing all calls with unit weights. -/
def full (J : P → Matrix O I ℝ) := stack J (fun _ => 1)

/-- Least total directional energy among all k-element selections. -/
def G (J : P → Matrix O I ℝ) (v : I → ℝ) (k : ℕ) :=
  sInf {g : ℝ | ∃ s : Finset P, s.card = k ∧ g = ∑ i ∈ s, actionSq (J i) v}

omit [DecidableEq I] in
theorem smallest (J : P → Matrix O I ℝ) (v : I → ℝ) {k : ℕ} (hk : k ≤ Fintype.card P) :
    ∃ s : Finset P, s.card = k ∧ G J v k = ∑ i ∈ s, actionSq (J i) v ∧
      ∀ i ∈ s, ∀ j ∉ s, actionSq (J i) v ≤ actionSq (J j) v := by
  sorry

variable [DecidableEq P]

/-- Keep selected calls with unit weights and set the remaining blocks to zero. -/
def select (J : P → Matrix O I ℝ) (s : Finset P) :=
  stack J (fun i => if i ∈ s then 1 else 0)

theorem deletion (J : P → Matrix O I ℝ) (v : I → ℝ) (hv : sizeSq v = 1)
    (τ : ℝ) {k : ℕ} (s : Finset P) (hk : k ≤ s.card) :
    numerical (select J s) τ ≤ above (full J) (τ^2 * G J v k) := by
  sorry

theorem weighted (J : P → Matrix O I ℝ) (v : I → ℝ) (hv : sizeSq v = 1)
    (τ : ℝ) {b : ℕ} (hb : ∀ i, (J i).rank ≤ b) (w : P → ℝ) (hw : ∀ i, 0 ≤ w i)
    (l : ℕ) (hl : l < Fintype.card P) :
    numerical (stack J w) τ ≤ l*b + above (full J) (τ^2 * G J v (l+1)) := by
  sorry

omit [DecidableEq P] in
theorem zero_stack (A : Matrix O I ℝ) (hz : A = 0) (τ : ℝ) : numerical A τ = 0 := by
  sorry

omit [DecidableEq P] in
theorem repetitions (J : P → Matrix O I ℝ) (r : P → ℕ) (τ : ℝ) :
    numerical (full (fun i : Σ p, Fin (r p) => J i.1)) τ =
      numerical (stack J (fun p => (r p : ℝ))) τ := by
  sorry

/-- Sort the indices, keeping every tied value with its multiplicity. -/
def ascending {α : Type} [Fintype α] (f : α → ℝ) : Fin (Fintype.card α) ≃ α :=
  let e := (Fintype.equivFin α).symm
  (Tuple.sort (f ∘ e)).trans e

def descending {α : Type} [Fintype α] (f : α → ℝ) := ascending (fun i => -f i)

/-- Decreasing eigenvalues of the full input Gram, indexed from zero. -/
def pooled (J : P → Matrix O I ℝ) (k : ℕ) : ℝ :=
  if h : k < Fintype.card I then
    eigen (full J) (descending (eigen (full J)) ⟨k,h⟩)
  else 0

def energy (J : P → Matrix O I ℝ) (v : I → ℝ) (i : Fin (Fintype.card P)) : ℝ :=
  actionSq (J (ascending (fun p => actionSq (J p) v) i)) v

/-- Use only for positive ranks at most min(n,pb) with positive r-th eigenvalue. -/
def cost (J : P → Matrix O I ℝ) (v : I → ℝ) (τ : ℝ) (b r : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin (Fintype.card P) => i.val*b < r),
    τ^2 * energy J v i / pooled J (r-1-i.val*b)

/-- A necessary strict inequality for every nonnegative whole-call weighting. -/
theorem coupled (J : P → Matrix O I ℝ) (v : I → ℝ) (hv : sizeSq v = 1)
    {τ : ℝ} (ht : 0 < τ) {b : ℕ} (_hb : 0 < b) (hrank : ∀ p, (J p).rank ≤ b)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {r : ℕ} (hr : 0 < r)
    (h : r ≤ numerical (stack J w) τ) :
    r ≤ min (Fintype.card I) (Fintype.card P * b) ∧
    0 < pooled J (r-1) ∧ cost J v τ b r < 1 := by
  sorry

end PLGASelection

noncomputable section
namespace PLGASelection
open Matrix Finset
variable {I O P D : Type} [Fintype I] [Fintype O] [Fintype P]
  [Fintype D] [DecidableEq I] [DecidableEq P]

/-- Mix energies before sorting. One distribution is used across all calls. -/
theorem coupled_mixture (J : P → Matrix O I ℝ)
    (v : D → I → ℝ) (hv : ∀ d, sizeSq (v d) = 1)
    (α : D → ℝ) (ha : ∀ d, 0 ≤ α d) (htot : ∑ d, α d = 1)
    {τ : ℝ} (ht : 0 < τ) {b : ℕ} (hb : 0 < b) (hrank : ∀ p, (J p).rank ≤ b)
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {r : ℕ} (hr : 0 < r)
    (h : r ≤ numerical (stack J w) τ) :
    let g := fun p => ∑ d, α d * actionSq (J p) (v d)
    r ≤ min (Fintype.card I) (Fintype.card P * b) ∧
    0 < pooled J (r-1) ∧
    (∑ i ∈ univ.filter (fun i : Fin (Fintype.card P) => i.val*b < r),
      τ^2 * g (ascending g i) / pooled J (r-1-i.val*b)) < 1 := by
  sorry

end PLGASelection
