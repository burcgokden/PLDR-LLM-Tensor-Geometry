module
public import Proofs.Selector

/-! A finite sandwich for the actual infimum, uniform in the label budget.
The upper remainder is δ^N. The recovery base is 1/δ, hence the cost is −log₂ δ bits. -/
@[expose] public section
noncomputable section
namespace PLGADistortion
open Matrix Finset IntegralSlices Filter Topology
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {d N m a b : ℕ} {c ints noG : Bool}

lemma density_range (d : ℕ) (c : Bool) : density d c ∈ Set.Ico 0 1 := by
  unfold density
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  have : count d c < (d+2)^2 := by
    have h := count_twice d c
    split at h <;> nlinarith
  exact_mod_cast this

lemma retained (hd : 1 ≤ d) (c : Bool) (N m : ℕ) :
    ∃ s : Finset (W d N), Covers (words (block d c) N) (Fin m) (↥s) ∧
      (s.card = Fintype.card (W d N) ∨
        m*count d c ^ N ≤ s.card * Fintype.card (W d N) + count d c ^ N) := by
  obtain ⟨q,hq,hb⟩ : ∃ q : ℕ, Rect (words (block d c) N) m q ∧
      m*count d c ^ N ≤ q * Fintype.card (W d N) + count d c ^ N := by
    by_cases hm : 2 ≤ m
    · refine ⟨_,iterate_rect (block d c) (grow d c) (grow_ge hd c) (grows d c hd) N m hm,?_⟩
      simp only [W,Index,Fintype.card_fun,Fintype.card_fin]
      exact (Nat.le_add_right _ _).trans (iter_bound hd c N m)
    · refine ⟨0,Rect.empty _ m,?_⟩
      simp only [zero_mul,zero_add]
      simpa using Nat.mul_le_mul_right (count d c ^ N) (show m ≤ 1 by omega)
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (W d N)))
    (min_le_right q _)
  rw [card_univ] at hs
  have he : Fintype.card (↥s) = Fintype.card (Fin s.card) := by simp
  refine ⟨s,Covers.rows (hq.trim (show s.card ≤ q by omega))
    (Fintype.equivOfCardEq he).toEmbedding,?_⟩
  rcases min_choice q (Fintype.card (W d N)) with e|e
  · right; rwa [hs,e]
  · left; exact hs.trans e

lemma attainable (hd : 1 ≤ d) :
    ∃ x ∈ lossSet T d N m a b c ints noG, x ≤ ideal d N m c + density d c ^ N := by
  obtain ⟨s,hs,hb⟩ := retained hd c N m
  refine ⟨_,member hs,?_⟩
  have hn : 0 < (Fintype.card (W d N) : ℝ) := by positivity
  rcases hb with he|he
  · rw [he,div_self hn.ne',sub_self]
    exact add_nonneg (le_max_left _ _) (pow_nonneg (density_range d c).1 _)
  refine le_trans ?_ (add_le_add_left (le_max_right 0 _) _)
  have he' : (m:ℝ)*count d c ^ N ≤ (s.card:ℝ)*Fintype.card (W d N) + (count d c:ℝ)^N :=
    by exact_mod_cast he
  rw [← dim_formula d N c,Fintype.card_prod,Nat.cast_mul] at he'
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ hn
  linarith

theorem finite_bounds (hd : 1 ≤ d) (ha : 0 < a) :
    let D := distortion T d N m a b c ints noG
    max 0 (1-(m:ℝ)*density d c ^ N - 2*b/a) ≤ D ∧
    D ≤ ideal d N m c + density d c ^ N := by
  obtain ⟨x,hx,h⟩ := attainable (T:=T) (N:=N) (m:=m) (a:=a) (b:=b)
    (c:=c) (ints:=ints) (noG:=noG) hd
  refine ⟨le_csInf ⟨x,hx⟩ (fun y hy => max_le (not_negative hy)
    (le_trans (sub_le_sub (le_max_right 0 _) le_rfl) (finite_lower ha hy))),?_⟩
  exact (csInf_le ⟨0,fun _ hy => not_negative hy⟩ hx).trans h

theorem uniform (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    [∀ n, Nonempty (T n)] (hd : 1 ≤ d) (c ints noG : Bool) (m a b : ℕ → ℕ)
    (ha : ∀ N, 0 < a N) (hb : Tendsto (fun N => (b N:ℝ)/a N) atTop (𝓝 0)) :
    Tendsto (fun N => distortion (T N) d N (m N) (a N) (b N) c ints noG -
      ideal d N (m N) c) atTop (𝓝 0) := by
  have hl : Tendsto (fun N => -(2*((b N:ℝ)/a N))) atTop (𝓝 0) := by
    simpa using (hb.const_mul 2).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl
    (tendsto_pow_atTop_nhds_zero_of_lt_one (density_range d c).1 (density_range d c).2) ?_ ?_
  · intro N
    have h := (finite_bounds (T:=T N) (N:=N) (m:=m N) (b:=b N)
      (c:=c) (ints:=ints) (noG:=noG) hd (ha N)).1
    dsimp only
    rw [← mul_div_assoc,le_sub_iff_add_le,add_comm,← sub_eq_add_neg,ideal]
    have hp : (0:ℝ) ≤ 2*b N/a N := by positivity
    rcases max_choice (0:ℝ) (1-m N*density d c ^ N) with e|e
    · rw [e]; exact le_trans (by linarith) ((le_max_left _ _).trans h)
    · rw [e]; exact (le_max_right _ _).trans h
  · intro N
    exact sub_le_iff_le_add'.mpr (finite_bounds hd (ha N)).2

theorem half (T : ℕ → Type) [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    [∀ n, Nonempty (T n)] (hd : 1 ≤ d) (c ints noG : Bool) (m a b : ℕ → ℕ)
    (ha : ∀ N, 0 < a N) (hb : Tendsto (fun N => (b N:ℝ)/a N) atTop (𝓝 0))
    (hm : Tendsto (fun N => (m N:ℝ)*density d c ^ N) atTop (𝓝 (1/2))) :
    Tendsto (fun N => distortion (T N) d N (m N) (a N) (b N) c ints noG) atTop (𝓝 (1/2)) := by
  have hi : Tendsto (fun N => ideal d N (m N) c) atTop (𝓝 (1/2)) := by
    have he : (1/2:ℝ) = max 0 (1-1/2:ℝ) := by norm_num
    rw [he]
    exact tendsto_const_nhds.max (tendsto_const_nhds.sub hm)
  simpa using (uniform T hd c ints noG m a b ha hb).add hi

end PLGADistortion
