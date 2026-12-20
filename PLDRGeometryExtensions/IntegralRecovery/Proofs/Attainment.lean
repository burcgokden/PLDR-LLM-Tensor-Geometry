module
public import Proofs.Uniform

/- Scaling the loss on a fixed dyadic grid gives a natural number.
   The least such number is realized by a feasible loss. -/
@[expose] public section
noncomputable section
open Matrix Finset IntegralSlices
namespace PLGADistortion
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {d N m a b : ℕ} {c ints noG : Bool}

/-- Clearing the grid denominator turns total squared error into an integer. -/
lemma scaled_loss_nat {x : ℝ} (hx : x ∈ lossSet T d N m a b c ints noG) :
    ∃ n : ℕ, x * (normSq T (W d N) * ((2:ℝ)^b)^2) = n := by
  obtain ⟨Z,H,D,E,_,hz,_,he,rfl⟩ := hx
  let Y := token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℤ)
  let R := (2:ℤ)^b • Y - Z - (2:ℤ)^(a+b) • H
  have hY : castZ Y = token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℝ) := by
    ext i j
    simp [Y,castZ,token,Matrix.one_apply]
  have hR : castZ R = (2:ℝ)^b • E := by
    have eq : castZ R = (2:ℝ)^b • castZ Y - castZ Z - (2:ℝ)^(a+b) • castZ H := by
      ext i j
      simp [R,castZ]
    rw [eq,hY,he,hz,smul_add,smul_add,smul_smul,← pow_add,add_comm b a]
    abel
  refine ⟨∑ j, ∑ i, (R i j).natAbs ^ 2, ?_⟩
  rw [← mul_assoc,div_mul_cancel₀ _ (norm_pos T (W d N)).ne',slice_mass]
  have e : mass E * ((2:ℝ)^b)^2 = mass (castZ R) := by
    rw [hR]
    simp only [mass,Matrix.smul_apply,smul_eq_mul,mul_pow,mul_comm _ (((2:ℝ)^b)^2),mul_sum]
  rw [e]
  simp [mass,castZ, sq_abs]

/-- The infimum on each fixed grid is a feasible loss, including at power zero. -/
theorem distortion_mem_lossSet (hd : 1 ≤ d) :
    distortion T d N m a b c ints noG ∈ lossSet T d N m a b c ints noG := by
  classical
  let S := lossSet T d N m a b c ints noG
  let k := normSq T (W d N) * ((2:ℝ)^b)^2
  have pos : 0 < k := mul_pos (norm_pos T (W d N)) (by positivity)
  have ex : ∃ n : ℕ, ∃ x ∈ S, x*k = n := by
    obtain ⟨x,hx,_⟩ := attainable (T:=T) (N:=N) (m:=m) (a:=a) (b:=b)
      (c:=c) (ints:=ints) (noG:=noG) hd
    obtain ⟨n,hn⟩ := scaled_loss_nat hx
    exact ⟨n,x,hx,hn⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec ex
  have lo : ∀ y ∈ S, x ≤ y := by
    intro y hy
    obtain ⟨n,hn⟩ := scaled_loss_nat hy
    apply (mul_le_mul_iff_left₀ pos).mp
    change x*k ≤ y*k
    rw [eq,show y*k = n from hn]
    exact_mod_cast Nat.find_min' ex (m:=n) ⟨y,hy,hn⟩
  change sInf S ∈ S
  rw [le_antisymm (csInf_le ⟨x,lo⟩ hx) (le_csInf ⟨x,hx⟩ lo)]
  exact hx

end PLGADistortion
