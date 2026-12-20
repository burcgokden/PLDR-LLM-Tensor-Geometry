module
public import SpectralCore.Spectrum
public import Proofs.Rate

@[expose] public section
noncomputable section
namespace PLGACompression
open Matrix Finset Filter Topology

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

def copies (A : Matrix K I ℝ) (n : ℕ) : Matrix (Word K n) (Word I n) ℝ :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

omit [Fintype K] [Fintype J] in
lemma copies_mul (A : Matrix K I ℝ) (B : Matrix I J ℝ) (n : ℕ) :
    copies (A*B) n = copies A n * copies B n := by
  ext x y
  simp only [copies,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => I) (fun i j => A (x i) j * B j (y i))]
  simp only [prod_mul_distrib]

variable [DecidableEq I]

omit [Fintype I] in
lemma copies_diag (v : I → ℝ) (n : ℕ) :
    copies (diagonal v) n = diagonal (fun x => ∏ i, v (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y; simp [copies]
  · have hn : ∃ i, x i ≠ y i := by
      by_contra! hn; exact h (funext hn)
    obtain ⟨i,hi⟩ := hn
    rw [diagonal_apply_ne _ h]
    exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

omit [Fintype I] in
lemma copies_one (n : ℕ) :
    copies (1 : Matrix I I ℝ) n = 1 := by
  simpa using copies_diag (fun _ : I => 1) n

variable {A : Matrix K I ℝ} {U : Matrix I I ℝ} {v : I → ℝ}

lemma Spectrum.power (h : Spectrum A U v) (n : ℕ) :
    Spectrum (copies A n) (copies U n) (fun x => ∏ i, v (x i)) := by
  constructor
  · change copies U n * copies Uᵀ n = _
    rw [← copies_mul,h.right,copies_one]
  · change copies Uᵀ n * copies U n = _
    rw [← copies_mul,h.left,copies_one]
  · rw [← copies_mul]
    rw [show (copies (A*U) n)ᵀ = copies ((A*U)ᵀ) n from rfl]
    rw [← copies_mul,h.gram,copies_diag]

lemma copies_mass (A : Matrix K I ℝ) (n : ℕ) :
    mass (copies A n) = mass A ^ n := by
  obtain ⟨U,v,h1,h2,h3,_⟩ := diag_basis A
  have h : Spectrum A U v := ⟨h1,h2,h3⟩
  rw [← (h.power n).total,← h.total,← Fintype.prod_sum (κ := fun _ : Fin n => I) (fun _ i => v i)]
  simp

def law (h : Spectrum A U v) (hm : 0 < mass A) : Source I where
  p i := v i / mass A
  nn i := div_nonneg (h.nn i) hm.le
  total := by rw [← sum_div,h.total,div_self hm.ne']

def Optimizes (A : Matrix K I ℝ) (p : I → ℝ) (b : ℕ) : Prop :=
  ∃ s : Finset I, Leading p b s ∧
    (∃ (X : Matrix I (↥s) ℝ) (Y : Matrix (↥s) I ℝ),
      mass (A - A * X * Y) / mass A = 1 - ∑ i ∈ s, p i) ∧
    ∀ B : Matrix K I ℝ, Factors B b →
      1 - ∑ i ∈ s, p i ≤ mass (A-B) / mass A

def Codes (A : Matrix K I ℝ) (R : ℝ) : Prop :=
  (∃ (b : ℕ → ℕ) (B : (n : ℕ) → Matrix (Word K n) (Word I n) ℝ),
    (∀ n, Factors (B n) (b n)) ∧ Tendsto (fun n => bits (b n) / n) atTop (𝓝 R) ∧
    Tendsto (fun n => mass (copies A n - B n) / mass (copies A n)) atTop (𝓝 0)) ∧
  ∀ (b : ℕ → ℕ) (B : (n : ℕ) → Matrix (Word K n) (Word I n) ℝ),
    (∀ n, Factors (B n) (b n)) → ∀ r < R, (∀ᶠ n in atTop, bits (b n) ≤ n * r) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1 - ε < mass (copies A n - B n) / mass (copies A n)

lemma Spectrum.atPower (h : Spectrum A U v) (hm : 0 < mass A) (n b : ℕ) :
    Optimizes (copies A n) (law h hm).prob b := by
  have ht : 0 < mass (copies A n) := by rw [copies_mass]; positivity
  have he : (fun x : Word I n => (∏ i, v (x i)) / mass (copies A n)) =
      (fun x => (law h hm).prob x) := by
    ext x; simp [law,Source.prob,prod_div_distrib,copies_mass]
  rw [← show _ = (law h hm).prob (n:=n) from he]
  exact (show Optimizes (copies A n) (fun x => (∏ i, v (x i)) /
    mass (copies A n)) b from bottleneck (h.power n) ht b)

lemma Spectrum.coding (h : Spectrum A U v) (hm : 0 < mass A) :
    Codes A (law h hm).entropy := by
  let P := law h hm
  constructor
  · obtain ⟨s,hr,ht⟩ := P.coding
    choose X Y he using fun n => (h.power n).attain (s n)
    refine ⟨fun n => (s n).card,fun n => copies A n * X n * Y n,
      fun n => ⟨↥(s n),inferInstance,by simp,_,_,rfl⟩,hr,?_⟩
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [he n,sub_div,div_self (by rw [copies_mass]; positivity),sum_div]
    have ha (x : Word I n) : (∏ i, v (x i)) / mass (copies A n) = P.prob x := by
      simp [P,law,Source.prob,prod_div_distrib,copies_mass]
    simp_rw [ha]
    have ht' := sum_add_sum_compl (s n) P.prob
    rw [P.mass] at ht'
    linarith
  · intro b B hB r hr hb ε hε
    choose s hs _ hc using fun n => h.atPower hm n (b n)
    have hs' : ∀ᶠ n in atTop, bits (s n).card ≤ n * r := by
      filter_upwards [hb] with n hn
      apply le_trans _ hn
      have hh := (hs n).1
      rw [hh]
      rcases min_choice (b n) (Fintype.card (Word I n)) with e|e
      · rw [e]
      have hnI : Nonempty I := by
        by_contra! h
        have hz := P.total
        simp at hz
      have hp : 0 < Fintype.card (Word I n) := Fintype.card_pos
      have hle : Fintype.card (Word I n) ≤ b n := by omega
      rw [e]
      exact (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity)
        (by have : 0 < b n := hp.trans_le hle; positivity)).mpr (by exact_mod_cast hle)
    filter_upwards [(P.strong_converse s r hr hs').eventually (gt_mem_nhds hε)] with n hn
    exact lt_of_lt_of_le (sub_lt_sub_left hn _) (hc n _ (hB n))

end PLGACompression
