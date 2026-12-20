module
public import Proofs.Entropy
public import SliceCore.Polar

@[expose] public section
noncomputable section
open Matrix Finset Filter Topology

namespace PLGAPrice
open Real IntegralSlices
open scoped Classical
variable {d : ℕ} {c : Bool}
-- Edge and Slot use the same distinguished coordinate. Preserve the witness
-- from Slot after moving the index types to the shared module.
set_option linter.auxLemma false in
attribute [local instance high] IntegralSlices.Slot._proof_1
abbrev Edge (d : ℕ) (c : Bool) := {m : Cell d // ¬(c = true ∧ s(m.1,m.2) = s(0,0))}

def fst (e : Edge d c) := e.val.1
def snd (e : Edge d c) := e.val.2
def pair (e : Edge d c) : Slot d c := ⟨s(fst e,snd e),e.property⟩

/-- Off-diagonal probability in each class, doubled on loops. -/
def joint (d : ℕ) (c : Bool) (u v : ℝ) (i j : Index d) : ℝ :=
  if c=true ∧ i=0 ∧ j=0 then 0 else
  (if i=0 ∨ j=0 then u else v) * (1 + if i=j then 1 else 0)

def orient (d : ℕ) (c : Bool) (u v : ℝ) (e : Edge d c) := joint d c u v (fst e) (snd e)

def uniformLaw (d : ℕ) (c : Bool) := orient d c (1/(2*count d c)) (1/(2*count d c))

def width (d : ℕ) : ℝ := (d:ℝ)+2

def optimalLaw (d : ℕ) :=
  orient d true (1/((width d)^2-1)) (1/(width d*(width d+1)))

def endpoint (d : ℕ) (i : Index d) : ℝ :=
  if i=0 then 1/(width d+1) else width d / ((width d)^2-1)

def objective (p : Edge d true → ℝ) :=
  (entropy (marginal p fst) + entropy (marginal p snd) + entropy (marginal p pair))/2

def bestValue (d : ℕ) :=
  log (width d^2-1) + log ((width d+1)/(2*width d))/2

def feature (d : ℕ) (c : Bool) : Tri (Index d) (Index d) (Cell d) :=
  fun i j b => (polar d c (i,j) b : ℝ)

def gram (d : ℕ) (c : Bool) (T : Type) : Tri (T × Index d) (T × Index d) (Cell d) :=
  fun i j b => if i.1=j.1 then feature d c i.2 j.2 b else 0

def bits (x : ℝ) := log x / log 2

end PLGAPrice
