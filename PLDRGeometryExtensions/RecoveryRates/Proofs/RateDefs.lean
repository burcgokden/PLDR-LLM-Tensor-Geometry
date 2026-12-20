module
public import Proofs.RankTools

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

/-- For each basis vector of the first input, a matrix acting on the second input. -/
abbrev Tensor (K A B L : Type) := A → Matrix L B K

def changeRing {R : Type} [CommRing R] [CommRing K] (f : R →+* K)
    (F : Tensor R A B L) : Tensor K A B L := fun a => (F a).map f

def tensor [CommRing K] (F : Tensor K A B L) (G : Tensor K C D J) :
    Tensor K (A × C) (B × D) (L × J) := fun a => F a.1 ⊗ₖ G a.2

def power [CommRing K] (F : Tensor K A B L) (n : ℕ) :
    Tensor K (Fin n → A) (Fin n → B) (Fin n → L) :=
  fun a => Matrix.of fun l b => ∏ i, F (a i) (l i) (b i)

/-- Span of all outputs with the second input restricted to U. -/
def outputs [Field K] [Fintype B] (F : Tensor K A B L) (U : Submodule K (B → K)) :
    Submodule K (L → K) := ⨆ a, U.map (F a).mulVecLin

def ratios [Field K] [Fintype B] (F : Tensor K A B L) : Set ℝ :=
  {x | ∃ U : Submodule K (B → K), 0 < finrank K U ∧
    x = (finrank K (outputs F U):ℝ) / finrank K U}

def gamma [Field K] [Fintype B] (F : Tensor K A B L) := sInf (ratios F)

def reduction (F : Tensor ℤ A B L) (p : ℕ) := changeRing (Int.castRingHom (ZMod p)) F

def primeRate [Fintype B] (F : Tensor ℤ A B L) (p : Nat.Primes) : ℝ :=
  letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
  gamma (reduction F p.val)

def gammaStar [Fintype B] (F : Tensor ℤ A B L) := sInf (Set.range (primeRate F))

def outer [CommRing K] (I : Type) : Tensor K I I (I × I) :=
  fun i => Matrix.of fun z j => if z=(i,j) then 1 else 0

def tokens [CommRing K] (F : Tensor K A B L) (T : Type) :
    Tensor K (T × A) (T × B) L :=
  fun i => Matrix.of fun l j => if i.1=j.1 then F i.2 l j.2 else 0

/-- Site maps are given on basis inputs. The B map is common to every label. -/
def recovers [CommRing K] [Fintype A] [Fintype B] [Fintype L]
    (F : Tensor K A B L) (G : Tensor K A B J) (m : ℕ) : Prop :=
  ∃ (P : Fin m → Matrix A A K) (Q : Matrix B B K) (R : Fin m → Matrix J L K),
    ∀ x, ∑ t, R t * (∑ a, P t a x • F a) * Q = G x

def feasible [CommRing K] [Fintype I] [Fintype L] (F : Tensor K I I L)
    (T : Type) [Fintype T] (n m : ℕ) :=
  recovers (tokens (power F n) (Fin n → T)) (tokens (outer (Fin n → I)) (Fin n → T)) m

def minimum [CommRing K] [Fintype I] [Fintype L] (F : Tensor K I I L)
    (T : Type) [Fintype T] (n : ℕ) := sInf {m : ℕ | feasible F T n m}

def rate (u : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (u n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 x)

end BilinearRates
