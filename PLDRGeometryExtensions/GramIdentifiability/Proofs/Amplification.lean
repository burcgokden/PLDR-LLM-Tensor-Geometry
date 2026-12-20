module
public import Proofs.Stability

@[expose] public section
noncomputable section
namespace PLGAStability
open Matrix Finset Filter Topology
open PLDR
variable {I : Type} [Fintype I] [Nonempty I] {ε m : ℝ}

def family (a t : ℝ) : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ => ![a+t,a-t]
def D (a t : ℝ) := PLDR.gram (family a t)
def U (a t : ℝ) := normalized 1 (fun _ => 1) (fun _ => 0) (D a t)

def coeff (x : ℝ) := x / Real.sqrt (1 + x^2)
def scale (x : ℝ) := Real.sqrt (1+x^2)
def secant (x y : ℝ) :=
  (scale y - y * (x+y) / (scale x + scale y)) / (scale x * scale y)

lemma scale_pos (x : ℝ) : 0 < scale x := by unfold scale; positivity

lemma secant_eq (x y : ℝ) : coeff x - coeff y = (x-y)*secant x y := by
  have hx := scale_pos x
  have hy := scale_pos y
  have ex : scale x ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have ey : scale y ^ 2 = 1+y^2 := Real.sq_sqrt (by positivity)
  change x / scale x - y / scale y = _
  unfold secant
  field_simp
  linarith only [congrArg (fun z => y*z) ex,congrArg (fun z => y*z) ey]

lemma center_form (a t : ℝ) (i : Fin 2) :
    center (D a t i) = ![t * family a t () i, -(t * family a t () i)] := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [D,family,PLDR.gram,center,mean,Fin.sum_univ_two] <;> ring

lemma normalized_form (a t : ℝ) (i : Fin 2) :
    U a t i = ![coeff (t * family a t () i), -coeff (t * family a t () i)] := by
  funext j
  fin_cases j <;>
    simp [U,normalized,PLDR.normalize,center_form,radial,denom,PLDR.sq,Fin.sum_univ_two,coeff,
      add_comm,neg_div]

theorem unique (a : ℝ) {t : ℝ} (ht : 0 < t) (T : Matrix Unit (Fin 2) ℝ)
    (h : normalized 1 (fun _ => 1) (fun _ => 0) (PLDR.gram T) = U a t) :
    PLDR.gram T = D a t := by
  have hg : AtMostOneZero (fun _ : Fin 2 => (1:ℝ)) := by simp [AtMostOneZero]
  obtain ⟨c,hc⟩ := (fiber_offset zero_lt_one hg (fun _ => 0)
    (gram_symm (family a t)) (gram_symm T)).mp h.symm
  have hdet : PLDR.gram T 0 0 * PLDR.gram T 1 1 = PLDR.gram T 0 1 ^ 2 := by simp [PLDR.gram];ring
  rw [hc,hc,hc] at hdet
  simp only [PLDR.gram,Fintype.sum_unique,family,Matrix.of_apply] at hdet
  norm_num at hdet
  have he : c * t^2 = 0 := by linarith only [hdet]
  have hh := (mul_eq_zero.mp he).resolve_right (by positivity)
  funext i j
  simpa [D,hh] using hc i j

lemma gram_gap (t : ℝ) : energy (D 2 (t/2) - D 1 t) = 36+9/4*t^4 := by
  simp [energy,PLDR.sq,D,PLDR.gram,family,Fin.sum_univ_two]
  ring

def relative (t : ℝ) :=
  2 * ((3/4:ℝ) * secant (t*(2+t/2)/2) (t*(1+t)))^2 +
  2 * ((3/4:ℝ) * secant (t*(2-t/2)/2) (t*(1-t)))^2

lemma signal_gap (t : ℝ) : energy (U 2 (t/2) - U 1 t) = (t^2)^2 * relative t := by
  simp only [energy,PLDR.sq,Fin.sum_univ_two,Pi.sub_apply,normalized_form]
  have neg (x y : ℝ) : (-x - -y)^2 = (x-y)^2 := by ring
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,neg,secant_eq]
  simp [family,relative,show t/2 * (2+t/2) = t*(2+t/2)/2 by ring,
    show t/2 * (2-t/2) = t*(2-t/2)/2 by ring]
  ring

theorem inverse_square :
    Tendsto (fun t : ℝ => t^2 * frob (D 2 (t/2) - D 1 t) / frob (U 2 (t/2) - U 1 t))
      (𝓝[>] 0) (𝓝 4) := by
  have hr : Continuous relative := by
    unfold relative secant scale
    fun_prop (disch := intros; positivity)
  have hz : relative 0 = 9/4 := by norm_num [relative,secant,scale]
  have h : Tendsto (fun t : ℝ => Real.sqrt (36+9/4*t^4) / Real.sqrt (relative t))
      (𝓝[>] 0) (𝓝 4) := by
    have h' : ContinuousAt (fun t : ℝ => Real.sqrt (36+9/4*t^4) / Real.sqrt (relative t)) 0 :=
      by fun_prop (disch := rw [hz];norm_num)
    have hv := h'.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    norm_num [hz,Real.sqrt_div] at hv
    exact hv
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  simp only [frob,gram_gap,signal_gap,Real.sqrt_mul (by positivity : 0 ≤ (t^2)^2),
    Real.sqrt_sq (_root_.sq_nonneg t)]
  rw [mul_div_mul_left _ _ (by positivity)]

theorem margin_limit (a k : ℝ) (i : Fin 2) :
    Tendsto (fun t : ℝ => margin 1 (center (D a (k*t) i))) (𝓝[>] 0) (𝓝 1) := by
  have he (t : ℝ) : margin 1 (center (D a (k*t) i)) =
      1 / ((k*t * family a (k*t) () i)^2 + 1) := by
    have h := margin_mul zero_lt_one (center (D a (k*t) i))
    rw [denom_sq zero_lt_one] at h
    apply (eq_div_iff (by positivity)).mpr
    simpa [center_form,PLDR.sq,Fin.sum_univ_two] using h
  simp_rw [he]
  have h : Continuous (fun t => 1 / ((k*t * family a (k*t) () i)^2 + 1)) := by
    fin_cases i <;> simp [family] <;> fun_prop (disch:=intros;positivity)
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

end PLGAStability
