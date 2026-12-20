module
public import Proofs.Orbit

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open Real
open scoped Classical
variable [Fintype E] [Fintype A] {n : ℕ}

def law (p : E → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def marginal (p : E → ℝ) (f : E → A) (i : A) := ∑ e, if f e = i then p e else 0

def entropy (p : E → ℝ) := ∑ i, p i * (-log (p i))

def product (p : E → ℝ) (n : ℕ) (x : Seq E n) := ∏ i, p (x i)

variable {p : E → ℝ}

lemma expect (p : E → ℝ) (f : E → A) (g : A → ℝ) :
    ∑ i, marginal p f i * g i = ∑ i, p i * g (f i) := by
  simp only [marginal,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma law.proj (hp : law p) (f : E → A) : law (marginal p f) := by
  refine ⟨fun i => sum_nonneg fun e _ => by split;exact hp.1 e;exact le_rfl,?_⟩
  simpa [hp.2] using expect p f (fun _ => 1)

lemma law.prod (hp : law p) (n : ℕ) : law (product p n) := by
  refine ⟨fun _ => prod_nonneg fun _ _ => hp.1 _,?_⟩
  unfold product
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => E) (fun _ e => p e)]
  simp [hp.2]

lemma law.entropy_power (hp : law p) (n : ℕ) : entropy (product p n) = n * entropy p := by
  induction n with
  | zero => simp [product,entropy]
  | succ n ih =>
    have e (x y : ℝ) : x*y*(-log (x*y)) = x*(-log x)*y + x*(y*(-log y)) := by
      by_cases hx : x=0
      · simp [hx]
      by_cases hy : y=0
      · simp [hy]
      rw [log_mul hx hy];ring
    have he (i : E) (u : Seq E n) :
        product p (n+1) (Fin.cons i u) = p i * product p n u := by
      simp [product,Fin.prod_univ_succ]
    rw [entropy,← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => E)),Fintype.sum_prod_type]
    have hh : ∑ u, product p n u = 1 := (hp.prod n).2
    change ∑ i, ∑ u : Seq E n, product p (n+1) (Fin.cons i u) *
      -log (product p (n+1) (Fin.cons i u)) = _
    simp only [he,e,sum_add_distrib,← mul_sum,hh,mul_one,← sum_mul,hp.2,one_mul]
    unfold entropy at *
    push_cast
    linarith

omit [Fintype A] in
lemma project_words (p : E → ℝ) (f : E → A) (n : ℕ) :
    marginal (product p n) (copies f n) = product (marginal p f) n := by
  ext i
  simp only [marginal,product]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => E)
    (fun k a => if f a = i k then p a else 0)]
  apply sum_congr rfl
  intro w _
  by_cases h : copies f n w = i
  · rw [ite_eq_left h]
    exact prod_congr rfl fun k _ => (ite_eq_left (show f (w k) = i k from congrFun h k)).symm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

lemma entropy_major {q : E → ℝ} (hp : law p) (hq : ∀ i, 0 < q i)
    (ht : ∑ i, q i ≤ 1) : entropy p ≤ ∑ i, p i * (-log (q i)) := by
  have he (i : E) : p i * (-log (p i)) ≤ p i * (-log (q i)) + (q i-p i) := by
    rcases (hp.1 i).eq_or_lt with h|h
    · simp [← h,(hq i).le]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hq i) h)
    rw [log_div (hq i).ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at h2
    linarith
  have h := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_add_distrib,sum_sub_distrib,hp.2] at h
  unfold entropy
  linarith

lemma orbit_cost (hp : law p) (f : E → A) (n : ℕ) :
    n * entropy (marginal p f) ≤
      ∑ w, product p n w * (log (Fintype.card (Orbit (copies f n w))) +
        Fintype.card A * log (n+1:ℕ)) := by
  let k := Fintype.card (A → Fin (n+1))
  let q (w : Seq A n) := 1 / ((k:ℝ)*Fintype.card (Orbit w))
  have hk : 0 < (k:ℝ) := by unfold k;positivity
  have ho (w : Seq A n) : 0 < (Fintype.card (Orbit w):ℝ) := by
    have _ : Nonempty (Orbit w) := ⟨⟨w,rfl⟩⟩
    positivity
  have hq (w : Seq A n) : 0 < q w := by have := ho w;unfold q;positivity
  have ht : ∑ w : Seq A n, q w ≤ 1 := by
    rw [← Fintype.sum_fiberwise hist q]
    have aux (h : A → Fin (n+1)) : ∑ w : {w : Seq A n // hist w = h}, q w ≤ 1/k := by
      let S := {w : Seq A n // hist w = h}
      have he (w : S) : q w.val = 1 / ((k:ℝ)*Fintype.card S) := by
        unfold q Orbit S
        simp_rw [w.property]
      change (∑ w : S, q w.val) ≤ _
      simp_rw [he]
      rw [sum_const,card_univ,nsmul_eq_mul]
      rcases isEmpty_or_nonempty S with h|h
      · simp [one_div,hk.le]
      exact le_of_eq (by field_simp)
    refine (sum_le_sum (s:=univ) fun h _ => aux h).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hk.ne'
  have h := entropy_major ((hp.proj f).prod n) hq ht
  rw [(hp.proj f).entropy_power,← project_words,expect] at h
  apply h.trans_eq
  apply sum_congr rfl
  intro w _
  have h1 := ho (copies f n w)
  unfold q
  rw [log_div (by norm_num) (by positivity),
    log_one,zero_sub,neg_neg,log_mul hk.ne' h1.ne']
  simp only [k,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]
  ring

lemma drop_log {u v K : ℝ} (hk : 0 ≤ K) (h : ∀ n : ℕ, n*u ≤ n*v + K * log (n+1:ℕ)) :
    u ≤ v := by
  by_contra! hn
  let δ := (u-v)/(2*(K+1))
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  have he : δ*(2*(K+1)) = u-v := div_mul_cancel₀ _ (by positivity)
  have hx : 0 < u-v-K*δ := by nlinarith
  obtain ⟨n,hN⟩ := exists_nat_gt (K*(δ-1-log δ)/(u-v-K*δ))
  rw [div_lt_iff₀ hx] at hN
  have hl := log_le_sub_one_of_pos (show 0 < δ*((n+1:ℕ):ℝ) by positivity)
  rw [log_mul hd.ne' (by positivity)] at hl
  have hb := h n
  push_cast at hl hb
  linarith only [hN,hb,mul_le_mul_of_nonneg_left hl hk]

theorem tight_price [Fintype B] [Fintype C] {F : Tri A B C}
    {x : E → A} {y : E → B} {z : E → C} {a b c : ℝ}
    (P : Price a b c) (h : support F x y z) (ht : Tight x y z) (hp : law p) :
    a * entropy (marginal p x) + b * entropy (marginal p y) +
    c * entropy (marginal p z) ≤ P.H F := by
  obtain ⟨ha,hb,hc⟩ := P.positive
  let k := a * Fintype.card A + b * Fintype.card B + c * Fintype.card C
  apply drop_log (show 0 ≤ k by unfold k; positivity)
  intro n
  have hv := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (orbit_cost hp x n) ha)
    (mul_le_mul_of_nonneg_left (orbit_cost hp y n) hb))
    (mul_le_mul_of_nonneg_left (orbit_cost hp z n) hc)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib] at hv
  have he : n*P.H F + k*log (n+1:ℕ) =
      ∑ w : Seq E n, product p n w * (n*P.H F + k*log (n+1:ℕ)) := by
    rw [← sum_mul,(hp.prod n).2,one_mul]
  rw [he]
  refine le_trans (le_trans (le_of_eq ?_) hv) ?_
  · ring
  apply sum_le_sum
  intro w _
  unfold k
  linarith only [mul_le_mul_of_nonneg_left (orbit_price P h ht w) ((hp.prod n).1 w)]

end PLGAPrice
