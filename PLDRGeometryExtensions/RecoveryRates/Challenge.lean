module
public import Mathlib

@[expose] public section
noncomputable section
open Matrix Finset Filter Topology

namespace IntegralSlices
/-- Feature indices at width d+2. -/
abbrev Index (d : ℕ) := Fin (d+2)
/-- Ordered input pairs or matrix entries. -/
abbrev Cell (d : ℕ) := Index d × Index d
variable {I J O : Type}

/-- Symmetric output dimension, with the constant direction removed when centered. -/
def count (d : ℕ) (c : Bool) : ℕ := (d+2)*(d+3)/2 - (if c then 1 else 0)

/-- Ceiling of the ratio of target dimension to source output rank at power N. -/
def ceiling (d : ℕ) (c : Bool) (N : ℕ) : ℕ :=
  ((d+2)^N * (d+2)^N + count d c ^ N - 1) / count d c ^ N

/-- Symmetric polarization of the matrix product, optionally followed by right centering. -/
def polar (d : ℕ) (c : Bool) : Matrix (Cell d) (Cell d) ℚ :=
  Matrix.of fun p q =>
    let x := p.1
    let y := p.2
    let i := q.1
    let j := q.2
    ((if x = i then (if y = j then 1 else 0) - (if c then (1:ℚ)/(d+2 : ℕ) else 0) else 0) +
     (if y = i then (if x = j then 1 else 0) - (if c then (1:ℚ)/(d+2 : ℕ) else 0) else 0)) / 2

/-- Read integer coefficients as rational numbers. -/
def asRat (X : Matrix I J ℤ) : Matrix I J ℚ := X.map (Int.castRingHom ℚ)

/-- Tensor power with the input and output sites regrouped into words. -/
def powerMat (X : Matrix (I × I) O ℚ) (N : ℕ) :
    Matrix ((Fin N → I) × (Fin N → I)) (Fin N → O) ℚ :=
  Matrix.of fun (x,y) a => ∏ i, X (x i,y i) (a i)

/-- Contract matching tokens and discard cross-token terms. -/
def token (T : Type) [DecidableEq T] {R : Type} [Zero R] (X : Matrix (I × I) O R) :
    Matrix ((T × I) × (T × I)) O R :=
  Matrix.of fun ((s,x),(t,y)) a => if s = t then X (x,y) a else 0

end IntegralSlices
open IntegralSlices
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
end PLGASelection
open PLGASelection
namespace PLGAInterpolation
variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype O]
variable {d N m : ℕ} {c : Bool}
/-- The coefficient of the reflected upper triangle is twice the symmetric one
above the diagonal, unchanged on it, and zero below it. -/
def weight (x : Cell d) : ℤ := if x.1 < x.2 then 2 else if x.1 = x.2 then 1 else 0

/-- The reflected upper triangle, followed by optional right centering. -/
def triangular (d : ℕ) (c : Bool) : Matrix (Cell d) (Cell d) ℚ :=
  Matrix.of fun x o => (weight x : ℚ) * polar d c x o

variable (K : Type) [Field K] [CharZero K] (T : Type) [Fintype T] [DecidableEq T]

/-- Arbitrary local maps, including mixing the token and feature indices.
Only the first map and the output map depend on the label. -/
def feasible (X : Matrix (Cell d) (Cell d) ℚ) (N m : ℕ) : Prop :=
  let W := Fin N → Index d
  ∃ (A : Fin m → Matrix (T × W) (T × W) K)
    (B : Matrix (T × W) (T × W) K)
    (L : Fin m → Matrix (Fin N → Cell d) (W × W) K),
    (∑ j, kronecker (A j) B * token T ((powerMat X N).map (Rat.castHom K)) *
      L j) = token T (1 : Matrix (W × W) (W × W) K)

/-- Identity or the orthogonal projection onto the zero-sum subspace. -/
def projected (d : ℕ) (c : Bool) : Matrix (Index d) (Index d) ℚ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if c then 1/((d+2:ℕ):ℚ) else 0

/-- Reflection of the upper triangle of a coefficient matrix unit. -/
def reflectUnit (x : Cell d) : Matrix (Index d) (Index d) ℚ :=
  Matrix.of fun i j => if x = (min i j, max i j) then 1 else 0

theorem triangular_entry (d : ℕ) (c : Bool) (x : Cell d) (i j : Index d) :
    triangular d c x (i,j) = (reflectUnit x * projected d c) i j := by
  sorry

end PLGAInterpolation
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

/-- Feature words of length N. -/
abbrev W (d N : ℕ) := Fin N → Index d
/-- Length-N words of output entries. -/
abbrev Outputs (d N : ℕ) := Fin N → Cell d

/-- Flattening of the token-contracted full matrix product. -/
def goal (T I : Type) [DecidableEq T] [DecidableEq I] :=
  token T (1 : Matrix (I × I) (I × I) ℝ)

/-- Exact real conversion identity with the same second-input map for every label. -/
def converts [DecidableEq I] (X : Matrix ((T × I) × (T × I)) O ℝ)
    (A : J → Matrix (T × I) (T × I) ℝ) (B : Matrix (T × I) (T × I) ℝ)
    (L : J → Matrix O (I × I) ℝ) : Prop :=
  ∑ j, kronecker (A j) B * X * L j = goal T I

/-- Exact rational conversion with integer site maps. -/
def integerMaps (T : Type) [Fintype T] [DecidableEq T] (X : Matrix (Cell d) (Cell d) ℚ)
    (N m : ℕ) : Prop :=
  ∃ (A : Fin m → Matrix (T × W d N) (T × W d N) ℤ)
    (B : Matrix (T × W d N) (T × W d N) ℤ)
    (L : Fin m → Matrix (Outputs d N) (W d N × W d N) ℤ),
    (∑ j, kronecker (asRat (A j)) (asRat B) * token T (powerMat X N) *
      asRat (L j)) = token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℚ)

/-- Rescale the input-pair rows of the symmetric polarization. -/
def scaleRows (d : ℕ) (c : Bool) (f : Cell d → ℝ) :=
  diagonal f * (polar d c).map (Rat.castHom ℝ)

/-- Swap the two input sites. -/
def flip (X : Matrix (I × I) O ℝ) := X.submatrix Prod.swap id

/-- Flatten the first site against the second input and the output. -/
def side (X : Matrix (I × I) O ℝ) : Matrix I (I × O) ℝ :=
  Matrix.of fun x p => X (x,p.1) p.2

/-- Affine interpolation, triangular at zero and symmetric at one. -/
def path (d : ℕ) (c : Bool) (t : ℝ) :=
  t • (polar d c).map (Rat.castHom ℝ) + (1-t) • (triangular d c).map (Rat.castHom ℝ)

/-- Bilinear evaluation of a coefficient array on two real input vectors. -/
def value (X : Matrix (I × I) O ℝ) (x y : I → ℝ) (o : O) :=
  ∑ i, ∑ j, x i * y j * X (i,j) o

/-- Tensor power with each of the three sites collected into words. -/
def word {R : Type} [CommSemiring R] (X : Matrix (I × I) O R) (N : ℕ) :
    Matrix ((Fin N → I) × (Fin N → I)) (Fin N → O) R :=
  Matrix.of fun z a => ∏ i, X (z.1 i,z.2 i) (a i)

/-- Existence of a real recovery at the specified parameter, power and budget. -/
def possible (T : Type) [Fintype T] [DecidableEq T] (d : ℕ) (c : Bool) (t : ℝ) (N m : ℕ) : Prop :=
  ∃ (A : Fin m → Matrix (T × W d N) (T × W d N) ℝ)
    (B : Matrix (T × W d N) (T × W d N) ℝ)
    (L : Fin m → Matrix (Outputs d N) (W d N × W d N) ℝ),
    converts (token T (word (path d c t) N)) A B L

/-- Number of feature words with fewer than q nonzero letters. -/
def R (d N q : ℕ) := ∑ j ∈ range q, N.choose j * (d+1)^j

theorem endpoint (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) :
    (feasible ℝ T (triangular d c) N m ↔ (d+2)^N ≤ m) ∧
    (integerMaps T (triangular d c) N m ↔ (d+2)^N ≤ m) := by
  sorry

theorem endpoint64 (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (m : ℕ) :
    (feasible ℝ T (triangular 62 true) 10 m ↔ 2^60 ≤ m) ∧
    (feasible ℝ T (polar 62 true) 10 m ↔ 882 ≤ m) := by
  sorry

theorem three_ranks (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d : ℕ) (c : Bool) (t : ℝ) :
    let F := token T (path d c t)
    (side F).rank = Fintype.card T * (d+2) ∧
    (side (flip F)).rank = Fintype.card T * (d+2) ∧ F.rank = count d c := by
  sorry

theorem same_diagonal (T : Type) [Fintype T] [DecidableEq T] (d : ℕ) (c : Bool) (t : ℝ)
    (x : T × Index d → ℝ) : value (token T (path d c t)) x x =
      value (token T ((polar d c).map (Rat.castHom ℝ))) x x := by
  sorry

theorem symmetry_iff (T : Type) [DecidableEq T] [Nonempty T] (d : ℕ) (c : Bool) (t : ℝ) :
    flip (token T (path d c t)) = token T (path d c t) ↔ t = 1 := by
  sorry

theorem generic (d N : ℕ) (c : Bool) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S, ∀ (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
      (m : ℕ), possible T d c t N m ↔ ceiling d c N ≤ m := by
  sorry

theorem simultaneous (d : ℕ) (c : Bool) (hd : 1 ≤ d) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S, ∀ (N : ℕ), 1 ≤ N →
      ∀ (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (m : ℕ),
        possible T d c t N m ↔ ceiling d c N ≤ m := by
  sorry

variable [DecidableEq I] [DecidableEq O] [DecidableEq J]
/-- Sum of the products of first-site and output operator norms over the labels. -/
def weightNorm (A : Fin m → Matrix I I ℝ) (L : Fin m → Matrix O J ℝ) :=
  ∑ j, op (A j) * op (L j)

theorem instability [Nonempty T] {q : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (A : Fin m → Matrix (T × W d N) (T × W d N) ℝ)
    (B : Matrix (T × W d N) (T × W d N) ℝ)
    (L : Fin m → Matrix (Outputs d N) (W d N × W d N) ℝ)
    (h : converts (token T (word (path d c t) N)) A B L)
    (hq : m * R d N q < (d+2)^N) :
    let n := (((d+2)^N : ℕ):ℝ)
    let r := (R d N q:ℝ)
    Real.sqrt ((n-m*r)/(n-r)) * (Real.sqrt 2 / t)^q ≤ op B * weightNorm A L := by
  sorry

theorem explicit [Nonempty T] {p k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hp : p.Prime) (hk : p ∣ k) (hs : ¬p ∣ 2*(d+2)) :
    possible T d c (1/(1+k)) N m ↔ ceiling d c N ≤ m := by
  sorry

theorem tenth_power (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (m : ℕ) :
    possible T 62 true (1/10) 10 m ↔ 882 ≤ m := by
  sorry

theorem norm_example [Nonempty T]
    (A : Fin 882 → Matrix (T × W 62 10) (T × W 62 10) ℝ)
    (B : Matrix (T × W 62 10) (T × W 62 10) ℝ)
    (L : Fin 882 → Matrix (Outputs 62 10) (W 62 10 × W 62 10) ℝ)
    (h : converts (token T (word (path 62 true (1/10)) 10)) A B L) :
    1260000000 < op B * weightNorm A L := by
  sorry

theorem approach (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (c : Bool) :
    Tendsto (fun j : ℕ => 1/(1+3*(j:ℝ))) atTop (𝓝 0) ∧
    (∀ j N m : ℕ, 1 ≤ N → (possible T 62 c (1/(1+3*j)) N m ↔ ceiling 62 c N ≤ m)) := by
  sorry

end PLGASeparation

end

noncomputable section
open Matrix Finset Filter Topology

namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

/-- For each basis vector of the first input, a matrix acting on the second input. -/
abbrev Tensor (K A B L : Type) := A → Matrix L B K

/-- Apply a ring homomorphism to every entry. -/
def changeRing {R : Type} [CommRing R] [CommRing K] (f : R →+* K)
    (F : Tensor R A B L) : Tensor K A B L := fun a => (F a).map f

/-- Tensor product, regrouping each of the three sites separately. -/
def tensor [CommRing K] (F : Tensor K A B L) (G : Tensor K C D J) :
    Tensor K (A × C) (B × D) (L × J) := fun a => F a.1 ⊗ₖ G a.2

/-- Tensor power in word coordinates. -/
def power [CommRing K] (F : Tensor K A B L) (n : ℕ) :
    Tensor K (Fin n → A) (Fin n → B) (Fin n → L) :=
  fun a => Matrix.of fun l b => ∏ i, F (a i) (l i) (b i)

/-- Span of all outputs with the second input restricted to U. -/
def outputs [Field K] [Fintype B] (F : Tensor K A B L) (U : Submodule K (B → K)) :
    Submodule K (L → K) := ⨆ a, U.map (F a).mulVecLin

/-- All dimension ratios on nonzero second-input subspaces. -/
def ratios [Field K] [Fintype B] (F : Tensor K A B L) : Set ℝ :=
  {x | ∃ U : Submodule K (B → K), 0 < finrank K U ∧
    x = (finrank K (outputs F U):ℝ) / finrank K U}

/-- Least dimension ratio. The expansion theorem proves attainment for a nonempty second alphabet. -/
def gamma [Field K] [Fintype B] (F : Tensor K A B L) := sInf (ratios F)

/-- Coefficient reduction modulo p. -/
def reduction (F : Tensor ℤ A B L) (p : ℕ) := changeRing (Int.castRingHom (ZMod p)) F

/-- Expansion over the prime field of order p. -/
def primeRate [Fintype B] (F : Tensor ℤ A B L) (p : Nat.Primes) : ℝ :=
  letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
  gamma (reduction F p.val)

/-- Minimum expansion over all prime reductions. -/
def gammaStar [Fintype B] (F : Tensor ℤ A B L) := sInf (Set.range (primeRate F))

/-- Target consisting of all ordered products of feature coordinates. -/
def outer [CommRing K] (I : Type) : Tensor K I I (I × I) :=
  fun i => Matrix.of fun z j => if z=(i,j) then 1 else 0

/-- Sum the bilinear outputs on matching token rows. -/
def tokens [CommRing K] (F : Tensor K A B L) (T : Type) :
    Tensor K (T × A) (T × B) L :=
  fun i => Matrix.of fun l j => if i.1=j.1 then F i.2 l j.2 else 0

/-- Site maps are given on basis inputs. The B map is common to every label. -/
def recovers [CommRing K] [Fintype A] [Fintype B] [Fintype L]
    (F : Tensor K A B L) (G : Tensor K A B J) (m : ℕ) : Prop :=
  ∃ (P : Fin m → Matrix A A K) (Q : Matrix B B K) (R : Fin m → Matrix J L K),
    ∀ x, ∑ t, R t * (∑ a, P t a x • F a) * Q = G x

/-- Exact recovery of all ordered products using m labels at power n. -/
def feasible [CommRing K] [Fintype I] [Fintype L] (F : Tensor K I I L)
    (T : Type) [Fintype T] (n m : ℕ) :=
  recovers (tokens (power F n) (Fin n → T)) (tokens (outer (Fin n → I)) (Fin n → T)) m

/-- Least feasible label count when recovery is possible. -/
def minimum [CommRing K] [Fintype I] [Fintype L] (F : Tensor K I I L)
    (T : Type) [Fintype T] (n : ℕ) := sInf {m : ℕ | feasible F T n m}

/-- Convergence of the nth root of the minimum count to x. -/
def rate (u : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (u n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 x)

end BilinearRates

namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Fintype I] [Fintype L] [Fintype T] {m : ℕ}
section
variable [CommRing K]

/-- Transposed matrix of the stacked tests for a family of first-input maps. -/
def system (F : Tensor K I I L) (a : Fin m → I × I → K) :
    Matrix (I × I) (Fin m × L) K :=
  Matrix.of fun p q => ∑ i, a q.1 (i,p.2) * F i q.2 p.1

/-- Existence of a test matrix with a right inverse, equivalently a left inverse before transposing. -/
def splits (F : Tensor K I I L) (m : ℕ) :=
  ∃ (a : Fin m → I × I → K) (Y : Matrix (Fin m × L) (I × I) K),
    system F a * Y = 1

end
end BilinearRates

namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

theorem gamma_tensor [Nonempty B] [Nonempty D] (F : Tensor K A B L) (G : Tensor K C D J) :
    gamma (tensor F G) = gamma F * gamma G := by
  sorry

theorem gamma_power [Nonempty B] (F : Tensor K A B L) (n : ℕ) :
    gamma (power F n) = gamma F ^ n := by
  sorry

theorem recovery_bound [Nonempty B] {F : Tensor K A B L} {G : Tensor K A B J} {m : ℕ}
    (h : recovers F G m) : gamma G ≤ m * gamma F := by
  sorry

theorem power_lower [Nonempty I] [Nonempty T] {F : Tensor K I I L} {n m : ℕ}
    (h : feasible F T n m) :
    (Fintype.card I:ℝ)^n ≤ m * gamma F ^ n := by
  sorry

theorem zero_impossible [Nonempty I] [Nonempty T] {F : Tensor K I I L} (hg : gamma F = 0)
    {n : ℕ} (hn : 0 < n) (m : ℕ) : ¬ feasible F T n m := by
  sorry

end BilinearRates

namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Fintype I] [Fintype L] [Nonempty I] [Field K]
theorem field_rate (F : Tensor K I I L) (T : Type) [Fintype T] [Nonempty T] (hg : 0 < gamma F) :
    (∀ n : ℕ, 0 < n → feasible F T n (minimum F T n) ∧
      ⌈((Fintype.card I:ℝ)/gamma F)^n⌉₊ ≤ minimum F T n ∧
      minimum F T n ≤ ⌈(2*(Fintype.card I:ℝ)^n+1)/gamma F^n⌉₊) ∧
    rate (minimum F T) ((Fintype.card I:ℝ)/gamma F) := by
  sorry

end BilinearRates

namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
section
variable [Fintype I] [Fintype L] [Fintype T] [Nonempty I]
theorem worst_prime (F : Tensor ℤ I I L) :
    ∃ p : Nat.Primes, gammaStar F = primeRate F p ∧
      ∀ q : Nat.Primes, gammaStar F ≤ primeRate F q := by
  sorry

variable [Nonempty T]
theorem integral_lower {F : Tensor ℤ I I L} {n m : ℕ} (h : feasible F T n m) :
    (Fintype.card I:ℝ)^n ≤ m * gammaStar F ^ n := by
  sorry

theorem star_zero {F : Tensor ℤ I I L} (hg : gammaStar F = 0)
    {n : ℕ} (hn : 0 < n) (m : ℕ) : ¬ feasible F T n m := by
  sorry

end
variable [Fintype I] [Fintype L] [Nonempty I]
theorem integral_system (F : Tensor ℤ I I L) (hg : 0 < gammaStar F) (n : ℕ) :
    splits (power F n) (2 * ⌈(2*(Fintype.card I:ℝ)^n+1)/gammaStar F^n⌉₊) := by
  sorry

theorem integer_rate (F : Tensor ℤ I I L) (T : Type) [Fintype T] [Nonempty T]
    (hg : 0 < gammaStar F) :
    (∀ n : ℕ, 0 < n → feasible F T n (minimum F T n) ∧
      ⌈((Fintype.card I:ℝ)/gammaStar F)^n⌉₊ ≤ minimum F T n ∧
      minimum F T n ≤ 2 * ⌈(2*(Fintype.card I:ℝ)^n+1)/gammaStar F^n⌉₊) ∧
    rate (minimum F T) ((Fintype.card I:ℝ)/gammaStar F) := by
  sorry

end BilinearRates

namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
open IntegralSlices
/-- Read the first input index as the matrix label. -/
def fromRows (M : Matrix (I × I) L ℝ) : Tensor ℝ I I L :=
  fun a => Matrix.of fun l b => M (a,b) l

-- Keep the characteristic-zero witness for this cast local. The earlier
-- interpolation formulas and this definition live in separate proof modules.
section
set_option linter.auxLemma false in
@[local instance high] lemma realForm._proof_1 :
    @CharZero ℝ Real.instDivisionRing.toRing.toSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne :=
  @FloorSemiring.instCharZero ℝ Real.instDivisionRing.toRing.toSemiring Real.partialOrder Real.instFloorRing.toFloorSemiring

/-- Extend the rational coefficient array to the reals. -/
def realForm (X : Matrix (I × I) L ℚ) : Tensor ℝ I I L := fromRows (X.map (Rat.castHom ℝ))

end

theorem expansion_minimum [Field K] [Fintype I] [Fintype L] [Nonempty I]
    (F : Tensor K A I L) :
    ∃ U : Submodule K (I → K), 0 < finrank K U ∧
      gamma F = (finrank K (outputs F U):ℝ) / finrank K U ∧
      ∀ V : Submodule K (I → K), gamma F * finrank K V ≤ (finrank K (outputs F V):ℝ) := by
  sorry

theorem polar_expansion (d : ℕ) (c : Bool) (hd : 1 ≤ d) :
    gamma (realForm (polar d c)) = (count d c:ℝ) / ((d:ℝ)+2) := by
  sorry

theorem triangular_expansion (d : ℕ) (c : Bool) :
    gamma (realForm (PLGAInterpolation.triangular d c)) = 1 := by
  sorry

end BilinearRates
