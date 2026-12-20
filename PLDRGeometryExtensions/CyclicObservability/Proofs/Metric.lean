module

public import Proofs.Counts

/-! The exact specialization with disabled residual branches, unit gains,
identity left factors and binary exponents or biases. -/
@[expose] public section
noncomputable section
namespace PLDR.Metric
open Matrix Wires Filter Topology

def removeMean {I : Type} [Fintype I] (x : I → ℝ) (j : I) :=
  x j - (∑ i, x i) / Fintype.card I

def unitGain {I : Type} [Fintype I] (ε : ℝ) (x : I → ℝ) (j : I) :=
  removeMean x j / Real.sqrt ((∑ i, (removeMean x i)^2) / Fintype.card I + ε)

def stack {I : Type} [Fintype I] : List ℝ → (I → ℝ) → (I → ℝ)
  | [], x => x
  | e :: es, x => unitGain e (stack es x)

def gain (es : List ℝ) := (es.map (fun e => (Real.sqrt e)⁻¹)).prod

def activation (z : ℝ) := z^2 / (1 + Real.exp (-z))
def slope := ((1+1) + (1+1+1) * Real.exp (-1)) / (1 + Real.exp (-1))^2

def interaction (tied selected : Bool) (δ z : ℝ) : ℝ :=
  if tied then
    if selected then activation (z+1) + δ else 1
  else
    let b : ℝ := if selected then 1 else 0
    (activation (z+b) + δ) - (activation b + δ)

def entry {I : Type} [Fintype I] (es : List ℝ) (tied selected : Bool) (δ : ℝ)
    (j : I) (x : I → ℝ) := interaction tied selected δ (stack es x j)

theorem gain_pos (es : List ℝ) (h : ∀ e ∈ es, 0 < e) : 0 < gain es := by
  induction es with
  | nil => simp [gain]
  | cons e es ih =>
    have a : 0 < e := h e (by simp)
    exact mul_pos (by positivity : 0 < (Real.sqrt e)⁻¹) (ih (fun i hi => h i (by simp [hi])))

theorem slope_pos : 0 < slope := by unfold slope; positivity

theorem at_shift (b : ℝ) :
    HasDerivAt activation
      ((2*b*(1+Real.exp (-b))+b^2*Real.exp (-b))/(1+Real.exp (-b))^2) b := by
  have h := hasDerivAt_id' b
  have a := (h.pow 2).div ((h.neg.exp).const_add 1) (by dsimp; positivity)
  convert! a using 1
  norm_num

theorem binary (tied selected : Bool) (δ : ℝ) :
    HasDerivAt (interaction tied selected δ) (if selected then slope else 0) 0 := by
  have shifted (b : ℝ) := ((at_shift b).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).add_const b) (by simp)).add_const δ
  cases tied <;> cases selected
  · convert! (shifted 0).sub_const (activation 0+δ) using 1
    simp
  · convert! (shifted 1).sub_const (activation 1+δ) using 1
    simp [slope]
    ring
  · exact hasDerivAt_const _ _
  · convert! shifted 1 using 1
    simp [slope]
    ring

variable {I : Type} [Fintype I]

theorem stack_zero (es : List ℝ) : stack es (0 : I → ℝ) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => funext j; simp [stack,ih,unitGain,removeMean]

theorem centered_twice [Nonempty I] (x : I → ℝ) :
    removeMean (removeMean x) = removeMean x := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hz : ∑ i, removeMean x i = 0 := by
    simp only [removeMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_div_cancel₀ _ hn,sub_self]
  funext i
  exact show removeMean x i - (∑ j, removeMean x j) / Fintype.card I = _ by rw [hz,zero_div,sub_zero]

theorem centered_path (u : ℝ → I → ℝ) (v : I → ℝ)
    (h : ∀ i, HasDerivAt (fun t => u t i) (v i) 0) (j : I) :
    HasDerivAt (fun t => removeMean (u t) j) (removeMean v j) 0 :=
  (h j).sub ((HasDerivAt.fun_sum (A := fun i t => u t i) (A' := v)
    (u := Finset.univ) (fun i _ => h i)).div_const _)

theorem layer_path (u : ℝ → I → ℝ) (v : I → ℝ) (h0 : u 0 = 0)
    (h : ∀ i, HasDerivAt (fun t => u t i) (v i) 0) (e : ℝ) (he : 0 < e) (j : I) :
    HasDerivAt (fun t => unitGain e (u t) j) ((Real.sqrt e)⁻¹ * removeMean v j) 0 := by
  have a := centered_path u v h
  have z : ∀ i, removeMean (u 0) i = 0 := fun i => by simp [h0,removeMean]
  have b := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (a i).pow 2)
  have r := ((b.div_const (Fintype.card I : ℝ)).add_const e).sqrt (by simp [z, he.ne'])
  have c := (a j).div r (by simp [z,Real.sqrt_ne_zero'.mpr he])
  convert! c using 1
  simp [z]
  have hp := Real.sqrt_pos.mpr he
  field_simp

theorem stack_path [Nonempty I] (es : List ℝ) (hne : es ≠ []) (h : ∀ e ∈ es, 0 < e)
    (v : I → ℝ) (j : I) :
    HasDerivAt (fun t : ℝ => stack es (t • v) j) (gain es * removeMean v j) 0 := by
  induction es generalizing j with
  | nil => contradiction
  | cons e es ih =>
    have he := h e (by simp)
    by_cases hn : es = []
    · subst es
      have a (i : I) : HasDerivAt (fun t : ℝ => (t • v) i) (v i) 0 := by
        simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
      simpa [gain,stack] using layer_path (fun t => t • v) v (by simp) a e he j
    have a := ih hn (fun i hi => h i (by simp [hi]))
    have b := layer_path (fun t => stack es (t • v)) (fun i => gain es * removeMean v i)
      (by simp [stack_zero]) a e he j
    have eq : removeMean (fun i => gain es * removeMean v i) j = gain es * removeMean v j := by
      conv_rhs => rw [← centered_twice v]
      simp only [removeMean,Finset.mul_sum,mul_sub,← mul_div_assoc]
    rw [eq,← mul_assoc] at b
    exact b

end PLDR.Metric
