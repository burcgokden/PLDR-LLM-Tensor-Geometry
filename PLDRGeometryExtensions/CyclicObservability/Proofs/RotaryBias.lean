module

public import Proofs.Rotary

/-! From the constant real query bias (1,0) in each adjacent pair to the
Vandermonde witness in Theorem 4.3. The unpaired coordinate is 1.
Positions start at zero. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible.Rotary
open Matrix Filter Topology Finset
variable {a d : ℕ}

def phase (freq : ℕ → ℝ) (j : Fin d) := Complex.exp ((freq (j.val/2) : ℂ) * Complex.I)

def nodes (freq : ℕ → ℝ) (j : Fin d) : ℂ :=
  if j.val/2*2+1 < d then
    if j.val%2 = 0 then phase freq j else starRingEnd ℂ (phase freq j)
  else 1

def rotatedBias (a d : ℕ) (freq : ℕ → ℝ) : Matrix (Fin a) (Fin d) ℝ :=
  Matrix.of fun i j => if j.val/2*2+1 < d then
    if j.val%2 = 0 then Real.cos (i.val*freq (j.val/2)) else Real.sin (i.val*freq (j.val/2))
    else 1

theorem components (freq : ℕ → ℝ) (i : Fin a) (j : Fin d) :
    phase freq j ^ i.val = Complex.exp (((i.val:ℝ)*freq (j.val/2) : ℝ) * (Complex.I : ℂ)) := by
  simp [phase,← Complex.exp_natCast_mul,mul_assoc]

theorem extract (freq : ℕ → ℝ) (j : Fin d) :
    ∃ b : Fin d → ℂ, ∀ i : Fin a,
      ∑ k, b k * (rotatedBias a d freq i k : ℂ) = nodes freq j ^ i.val := by
  by_cases h : j.val/2*2+1 < d
  · let u : Fin d := ⟨j.val/2*2,Nat.lt_trans (Nat.lt_succ_self _) h⟩
    let v : Fin d := ⟨j.val/2*2+1,by omega⟩
    have realPart (i : Fin a) : rotatedBias a d freq i u = (phase freq j ^ i.val).re := by
      rw [components,Complex.exp_ofReal_mul_I_re]
      simp [rotatedBias,u,h]
    have imagPart (i : Fin a) : rotatedBias a d freq i v = (phase freq j ^ i.val).im := by
      rw [components,Complex.exp_ofReal_mul_I_im]
      have he : (j.val/2*2+1)/2 = j.val/2 := by omega
      simp [rotatedBias,v,h,he]
    by_cases e : j.val%2 = 0
    · refine ⟨Pi.single u 1 + Pi.single v Complex.I, fun i => ?_⟩
      simp only [Pi.add_apply,add_mul,sum_add_distrib]
      simp [Pi.single_apply,ite_mul,nodes,h,e,realPart,imagPart,mul_comm Complex.I,Complex.re_add_im]
    · refine ⟨Pi.single u 1 + Pi.single v (-Complex.I), fun i => ?_⟩
      simp only [Pi.add_apply,add_mul,sum_add_distrib]
      simp [Pi.single_apply,ite_mul,nodes,h,e,realPart,imagPart,mul_comm Complex.I]
      rw [← map_pow]
      exact (by simpa only [Complex.conj_re,Complex.conj_im,Complex.ofReal_neg,neg_mul] using (Complex.re_add_im (starRingEnd ℂ (phase freq j ^ i.val))))
  · exact ⟨Pi.single j 1,fun i => by simp [Pi.single_apply,ite_mul,nodes,h,rotatedBias]⟩

theorem windows {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (freq : ℕ → ℝ) (hd : Function.Injective (nodes (d:=d) freq))
    (Q : Θ → Matrix (Fin a) (Fin d) ℝ)
    (ha : ∀ i j θ, AnalyticAt ℝ (fun x => Q x i j) θ)
    (u : Θ) (hu : Q u = rotatedBias a d freq) :
    ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, (Q θ).rank = min a d ∧
      ∀ (ν : ℕ), 1 ≤ ν → ∀ U : Matrix (Fin a) (Fin ν) ℝ,
        Uᵀ * U = 1 → (Q θ)ᵀ * U = 0 → d+ν ≤ a := by
  choose b hb using fun j : Fin d => extract (a:=a) freq j
  exact generic_windows Q ha u _ (fun _ => 1) b hd (by simp)
    (fun i j => by rw [hu,one_mul]; exact hb j i)


open scoped Matrix.Norms.Elementwise ContDiff
variable {M : ℕ}

/-- Rotate adjacent coordinates of an arbitrary real vector. -/
def turn (freq : ℕ → ℝ) (n : ℕ) (v : Fin d → ℝ) (j : Fin d) : ℝ :=
  if h : j.val/2*2+1 < d then
    let u : Fin d := ⟨j.val/2*2,Nat.lt_trans (Nat.lt_succ_self _) h⟩
    let w : Fin d := ⟨j.val/2*2+1,h⟩
    let t := (n : ℝ) * freq (j.val/2)
    if j.val%2 = 0 then Real.cos t * v u - Real.sin t * v w
    else Real.sin t * v u + Real.cos t * v w
  else v j

def biasVector (d : ℕ) (j : Fin d) : ℝ := if j.val%2 = 0 then 1 else 0

theorem rotated_input (freq : ℕ → ℝ) (i : Fin a) (j : Fin d) :
    turn freq i.val (biasVector d) j = rotatedBias a d freq i j := by
  by_cases h : j.val/2*2+1 < d
  · simp [turn,biasVector,rotatedBias,h]
  have e : j.val%2 = 0 := by omega
  simp [turn,biasVector,rotatedBias,h,e]

/-- The hidden matrix is arbitrary. In particular its rows may repeat. -/
def affine (freq : ℕ → ℝ) (H : Matrix (Fin a) (Fin M) ℝ)
    (p : Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ)) : Matrix (Fin a) (Fin d) ℝ :=
  Matrix.of fun i j => turn freq i.val (fun k => (H*p.1) i k + p.2 k) j

theorem affine_windows (freq : ℕ → ℝ) (hd : Function.Injective (nodes (d:=d) freq))
    (H : Matrix (Fin a) (Fin M) ℝ) :
    ∃ G : Set (Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ)), IsOpen G ∧ Dense G ∧
      ∀ p ∈ G, (affine freq H p).rank = min a d ∧
      ∀ (ν : ℕ), 1 ≤ ν → ∀ U : Matrix (Fin a) (Fin ν) ℝ,
        Uᵀ * U = 1 → (affine freq H p)ᵀ * U = 0 → d+ν ≤ a := by
  apply windows freq hd (affine freq H) _ (0,biasVector d)
  · ext i j
    simp only [affine,of_apply,Matrix.mul_zero,Matrix.zero_apply,zero_add,rotated_input]
  · intro i j p
    apply ContDiffAt.analyticAt
    have g (k : Fin d) : ContDiffAt ℝ ω
        (fun y : Matrix (Fin M) (Fin d) ℝ × (Fin d → ℝ) => (H*y.1) i k + y.2 k) p := by
      simp only [Matrix.mul_apply]
      fun_prop
    simp only [affine,of_apply,turn]
    split
    · split
      · exact (contDiffAt_const.mul (g _)).sub (contDiffAt_const.mul (g _))
      · exact (contDiffAt_const.mul (g _)).add (contDiffAt_const.mul (g _))
    · exact g _

end PLDR.Visible.Rotary
