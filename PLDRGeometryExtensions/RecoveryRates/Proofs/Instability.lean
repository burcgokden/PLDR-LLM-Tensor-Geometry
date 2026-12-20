module
public import Proofs.Tail

@[expose] public section
noncomputable section
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

open PLGACompression PLGASelection

variable [DecidableEq I] [DecidableEq O] [DecidableEq J]
def weightNorm (A : Fin m → Matrix I I ℝ) (L : Fin m → Matrix O J ℝ) :=
  ∑ j, op (A j) * op (L j)

omit [DecidableEq O] in
lemma weight_nn (A : Fin m → Matrix I I ℝ) (L : Fin m → Matrix O J ℝ) :
    0 ≤ weightNorm A L :=
  sum_nonneg fun _ _ => mul_nonneg (op_nn _) (op_nn _)

lemma lift_error (A : Fin m → Matrix I I ℝ) (L : Fin m → Matrix O J ℝ)
    (X Y : Matrix I O ℝ) :
    mass ((∑ i, A i * X * L i) - (∑ i, A i * Y * L i)) ≤
      weightNorm A L ^ 2 * mass (X-Y) := by
  have h : fro ((∑ i, A i * X * L i) - (∑ i, A i * Y * L i)) ≤ weightNorm A L * fro (X-Y) := by
    rw [← sum_sub_distrib,weightNorm,sum_mul]
    apply le_trans (fro_sum _)
    apply sum_le_sum
    intro i _
    rw [← Matrix.sub_mul,← Matrix.mul_sub]
    refine (fro_post _ _).trans ?_
    rw [mul_comm (op (A i)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (fro_pre _ _) (op_nn _)
  simpa only [mul_pow,fro_sq] using pow_le_pow_left₀ (fro_nonneg _) h 2

lemma ratio {t n m r b k z : ℝ} {q : ℕ} (ht : 0 < t) (hn : m*r < n)
    (hm : 1 ≤ m) (hr : 0 ≤ r) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (h1 : 1 ≤ b^2*z)
    (h2 : n*z ≤ m*r*z + k^2*((n-r)*(t^2/2)^q)) :
    Real.sqrt ((n-m*r)/(n-r)) * (Real.sqrt 2 / t)^q ≤ b*k := by
  have hnr : 0 < n-r := by nlinarith
  have hnm : 0 < n-m*r := by linarith
  apply le_of_sq_le_sq _ (mul_nonneg hb hk)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm q 2,pow_mul,
    div_pow,Real.sq_sqrt (by norm_num),mul_pow]
  have h3 : n-m*r ≤ b^2 * (k^2 * ((n-r)*(t^2/2)^q)) := by
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg b),
      mul_le_mul_of_nonneg_left h1 hnm.le]
  rw [show ((2:ℝ)/t^2)^q = ((t^2/2)^q)⁻¹ by rw [← inv_pow,inv_div],← div_eq_mul_inv,
    div_le_iff₀ (by positivity),div_le_iff₀ hnr]
  linarith only [h3]

theorem instability [Nonempty T] {q : ℕ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (A : Fin m → Matrix (T × W d N) (T × W d N) ℝ)
    (B : Matrix (T × W d N) (T × W d N) ℝ)
    (L : Fin m → Matrix (Outputs d N) (W d N × W d N) ℝ)
    (h : converts (token T (word (path d c t) N)) A B L)
    (hq : m * R d N q < (d+2)^N) :
    let n := (((d+2)^N : ℕ):ℝ)
    let r := (R d N q:ℝ)
    Real.sqrt ((n-m*r)/(n-r)) * (Real.sqrt 2 / t)^q ≤ op B * weightNorm A L := by
  obtain ⟨u⟩ := ‹Nonempty T›
  have hm : 1 ≤ m := by
    have hl := path_lower (T:=T) (d:=d) (N:=N) (m:=m) (c:=c) (t:=t) ⟨A,B,L,h⟩
    rw [ceiling_le] at hl
    by_contra! hn
    rw [show m=0 by omega,zero_mul] at hl
    exact (show 0 < (d+2)^N * (d+2)^N by positivity).not_ge hl
  obtain ⟨y,_,hB⟩ := h.preimage (u,0)
  have h1 := upper Bᵀ y
  rw [actionSq,hB,← op_sq,op_flip,show sizeSq (Pi.single (u,(0:W d N)) 1) = 1 by
    simp [sizeSq,dotProduct,Pi.single_apply]] at h1
  refine ratio ht (by exact_mod_cast hq) (by exact_mod_cast hm) (by positivity)
    (op_nn _) (weight_nn _ _) h1 ?_
  obtain ⟨Y,hr,he⟩ := truncate c ht ht1 u d N q
  let M := ∑ i, A i * Y * L i
  have hm' : (M.rank:ℝ) ≤ (m:ℝ)*R d N q := by
    exact_mod_cast (rank_budget A L Y).trans (Nat.mul_le_mul_left m hr)
  have hh := residual (fixY (goal T (W d N)) y) M (sizeSq y) (target_op y)
  rw [target_mass,show Fintype.card (W d N) = (d+2)^N by simp [W,Index]] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_right hm' (size_nn _)) ?_)
  rw [h.fix y,hB]
  exact (lift_error A L _ Y).trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem explicit [Nonempty T] {p k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hp : p.Prime) (hk : p ∣ k) (hs : ¬p ∣ 2*(d+2)) :
    possible T d c (1/(1+k)) N m ↔ ceiling d c N ≤ m := by
  rw [← exact_blend ℝ T hd hN hp hk hs]
  have h : word (path d c (1/(1+k))) N =
      (powerMat (blend d c k) N).map (Rat.castHom ℝ) := by
    ext ⟨x,y⟩ a
    simp [word,path,blend,powerMat]
  unfold possible
  rw [h]
  rfl

theorem tenth_power (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (m : ℕ) :
    possible T 62 true (1/10) 10 m ↔ 882 ≤ m := by
  rw [show (1:ℝ)/10 = 1/(1+(9:ℕ)) by norm_num,
    explicit (p:=3) (k:=9) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rfl

theorem norm_example [Nonempty T]
    (A : Fin 882 → Matrix (T × W 62 10) (T × W 62 10) ℝ)
    (B : Matrix (T × W 62 10) (T × W 62 10) ℝ)
    (L : Fin 882 → Matrix (Outputs 62 10) (W 62 10 × W 62 10) ℝ)
    (h : converts (token T (word (path 62 true (1/10)) 10)) A B L) :
    1260000000 < op B * weightNorm A L := by
  have hnum : R 62 10 8 = 486061044479452 := by decide
  have hq : 882 * R 62 10 8 < (62+2)^10 := by rw [hnum];decide
  apply lt_of_lt_of_le _ (instability (by norm_num) (by norm_num) A B L h hq)
  rw [hnum]
  refine (show ∀ x : ℝ, 0 ≤ x → (1260000000:ℝ)^2 < x^2 → 1260000000 < x from
    fun x hx he => lt_of_not_ge fun h => he.not_ge (pow_le_pow_left₀ hx h 2)) _ (by positivity) ?_
  rw [mul_pow,Real.sq_sqrt (by norm_num),← pow_mul,show 8*2=2*8 by decide,
    pow_mul,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem approach (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (c : Bool) :
    Tendsto (fun j : ℕ => 1/(1+3*(j:ℝ))) atTop (𝓝 0) ∧
    (∀ j N m : ℕ, 1 ≤ N → (possible T 62 c (1/(1+3*j)) N m ↔ ceiling 62 c N ≤ m)) := by
  constructor
  · apply tendsto_const_nhds.div_atTop
    refine tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro j
    change (j:ℝ) ≤ 1+3*j
    linarith [show (0:ℝ) ≤ j by positivity]
  · intro j N m hN
    simpa using explicit (T:=T) (p:=3) (d:=62) (k:=3*j) (c:=c) (m:=m) (by decide)
      hN (by decide) (dvd_mul_right _ _) (by decide)

end PLGASeparation
