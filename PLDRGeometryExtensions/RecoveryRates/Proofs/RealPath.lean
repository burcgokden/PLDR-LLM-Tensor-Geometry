module
public import Proofs.ExamplesRates
public import Proofs.Flattenings

/- Expansion of the real interpolation. Pivot coordinates control the
   kernel on arbitrary second-input subspaces, including after centering. -/
@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Module IntegralSlices
variable {d k : ℕ} {c : Bool} {t : ℝ}

namespace Path
open PLGASeparation (scaleRows)
abbrev inputs (d k : ℕ) := Index d × Fin k → ℝ
def entry (X : Matrix (Index d) (Fin k) ℝ) (v : inputs d k) (i j : Index d) : ℝ :=
  ∑ b, X j b * v (i,b)

def pair (f : Cell d → ℝ) (X : Matrix (Index d) (Fin k) ℝ) (v : inputs d k)
    (i j : Index d) :=
  f (i,j) * entry X v i j + f (j,i) * entry X v j i

lemma expand (f : Cell d → ℝ) (X : Matrix (Index d) (Fin k) ℝ)
    (v : inputs d k) (c : Bool) (p : Cell d) :
    (probe (fromRows (scaleRows d c f)) X *ᵥ v) p =
      ∑ i, ∑ j, scaleRows d c f (i,j) p * entry X v i j := by
  simp only [Matrix.mulVec, dotProduct, probe, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    fromRows, entry, sum_mul, mul_sum, mul_assoc]
  apply sum_congr rfl
  intro i _
  exact sum_comm

lemma delta (f : Cell d → ℝ) (x y i j l : Index d) (c : Bool) :
    2 * (scaleRows d c f (x,y) (i,j) - scaleRows d c f (x,y) (i,l)) =
      ((if x=i then if y=j then f (x,y) else 0 else 0) +
       (if y=i then if x=j then f (x,y) else 0 else 0)) -
      ((if x=i then if y=l then f (x,y) else 0 else 0) +
       (if y=i then if x=l then f (x,y) else 0 else 0)) := by
  simp [scaleRows,diagonal_mul,polar]
  by_cases hx : x=i <;> by_cases hy : y=i <;>
    simp [hx,hy] <;> split_ifs <;> push_cast <;> ring

/-- Differences along each row cancel the centering term. -/
lemma constant (f : Cell d → ℝ) (X : Matrix (Index d) (Fin k) ℝ)
    (v : inputs d k) (h : probe (fromRows (scaleRows d c f)) X *ᵥ v = 0) (i j l : Index d) :
    pair f X v i j = pair f X v i l := by
  have hh := congrArg (fun z : Cell d → ℝ => 2 * (z (i,j)-z (i,l))) h
  dsimp only [Pi.zero_apply] at hh
  rw [expand,expand,← sum_sub_distrib] at hh
  simp only [← sum_sub_distrib, ← sub_mul, mul_sum, ← mul_assoc, delta] at hh
  simp only [sub_mul, add_mul,
    ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hh
  exact sub_eq_zero.mp (by simpa [pair] using hh)

lemma uncentered (f : Cell d → ℝ) (X : Matrix (Index d) (Fin k) ℝ)
    (v : inputs d k) (h : probe (fromRows (scaleRows d false f)) X *ᵥ v = 0)
    (i : Index d) : f (i,i) * entry X v i i = 0 := by
  have e : ∀ x y, scaleRows d false f (x,y) (i,i) =
      if x=i then if y=i then f (x,y) else 0 else 0 := by
    intro x y
    by_cases hx : x=i <;> by_cases hy : y=i <;>
      simp [scaleRows,diagonal_mul,polar,hx,hy]
  have hh := congrFun h (i,i)
  rw [expand] at hh
  simp [e,ite_mul] at hh
  exact mul_eq_zero.mpr hh

/-- The strict triangle of the pivot block and one scalar if centering is active. -/
abbrev Extra (k : ℕ) (c : Bool) := (Σ i : Fin k, Fin i.val) ⊕ Fin (if c then 1 else 0)

def record (X : Matrix (Index d) (Fin k) ℝ) (p : Fin k ↪ Index d) (c : Bool) :
    inputs d k →ₗ[ℝ] (Extra k c → ℝ) where
  toFun v
    | .inl ⟨i,j⟩ => entry X v (p i) (p ⟨j.val, j.isLt.trans i.isLt⟩)
    | .inr _ => entry X v 0 0
  map_add' v w := by
    funext s
    rcases s with ⟨i,j⟩ | _
    all_goals simp [entry,mul_add,sum_add_distrib]
  map_smul' r v := by
    funext s
    rcases s with ⟨i,j⟩ | _
    all_goals simp [entry,mul_sum,mul_left_comm]

lemma zero_pair (f : Cell d → ℝ) (X : Matrix (Index d) (Fin k) ℝ)
    (v : inputs d k) (h : probe (fromRows (scaleRows d c f)) X *ᵥ v = 0)
    (hz : c = true → entry X v 0 0 = 0) (i j : Index d) : pair f X v i j = 0 := by
  rw [constant f X v h i j 0, show pair f X v i 0 = pair f X v 0 i by unfold pair; ring,
    constant f X v h 0 i 0]
  unfold pair
  cases c
  · rw [uncentered f X v h 0,add_zero]
  · simp [hz rfl]

/-- In the kernel, vanishing recorded entries force all pivot rows to vanish.
The equations with one pivot index then force every remaining row to vanish. -/
lemma kernel (f : Cell d → ℝ) (hf : ∀ i, f i ≠ 0)
    (X : Matrix (Index d) (Fin k) ℝ) (p : Fin k ↪ Index d)
    (q : Fin k ↪ Fin k) (hq : IsUnit (X.submatrix p q))
    (v : inputs d k) (h : probe (fromRows (scaleRows d c f)) X *ᵥ v = 0)
    (hr : record X p c v = 0) : v = 0 := by
  have h0 (hc : c = true) : entry X v 0 0 = 0 := by
    subst c
    exact congrFun hr (.inr ⟨0,by simp⟩)
  have lift (i : Index d) (hi : ∀ j, entry X v i (p j) = 0) (a : Fin k) : v (i,a) = 0 := by
    let e := Equiv.ofBijective q ⟨q.injective,Finite.surjective_of_injective q.injective⟩
    have he : (fun j => v (i, q j)) = 0 := by
      apply Matrix.mulVec_injective_of_isUnit hq
      rw [mulVec_zero]
      funext j
      exact (e.sum_comp (fun l => X (p j) l * v (i,l))).trans (hi j)
    obtain ⟨a,rfl⟩ := e.surjective a
    exact congrFun he a
  have tr (i j : Fin k) (hij : j < i) : entry X v (p i) (p j) = 0 :=
    congrFun hr (.inl ⟨i,⟨j.val,hij⟩⟩)
  have he (i j : Fin k) : entry X v (p i) (p j) = 0 := by
    have hh := zero_pair f X v h h0 (p i) (p j)
    unfold pair at hh
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [tr j i hij,mul_zero,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (hf _)
    · exact (mul_eq_zero.mp (show f (p i,p i) * entry X v (p i) (p i) = 0 by linarith)).resolve_left (hf _)
    · exact tr i j hji
  funext ⟨i,a⟩
  refine lift i ?_ a
  intro j
  have hh := zero_pair f X v h h0 i (p j)
  have hz : entry X v (p j) i = 0 := by simp [entry,lift (p j) (he j)]
  rw [pair,hz,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (hf _)

lemma dimension (f : Cell d → ℝ) (hf : ∀ i, f i ≠ 0) (c : Bool)
    (X : Matrix (Index d) (Fin k) ℝ) (hr : X.rank = k) :
    (d+2)*k ≤ (probe (fromRows (scaleRows d c f)) X).rank +
      ((∑ i : Fin k, i.val) + if c then 1 else 0) := by
  obtain ⟨p,q,hq⟩ := pivot X hr
  let M := probe (fromRows (scaleRows d c f)) X
  let s := LinearMap.ker M.mulVecLin
  have hi : Function.Injective ((record X p c).comp s.subtype) := by
    intro v w h
    apply sub_eq_zero.mp
    refine Subtype.ext (kernel f hf X p q hq _ (c:=c) (v-w).property ?_)
    change record X p c (v.val - w.val) = 0
    rw [map_sub,sub_eq_zero]
    exact h
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  have eq := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_prod,Fintype.card_fin] at eq
  rw [finrank_pi,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at hb
  simp only [Fintype.card_fin] at hb
  simp only [Index,Fintype.card_fin] at eq
  rw [← eq]
  exact Nat.add_le_add_left hb _

/-- The surplus over the required ratio is (w-k)(k/2-c/w). -/
lemma arithmetic (c : Bool) (hk : 0 < k) (hw : k ≤ d+2) {s : ℕ}
    (hs : (d+2)*k ≤ s + ((∑ i : Fin k, i.val) + if c then 1 else 0)) :
    (count d c:ℝ) / (d+2:ℝ) ≤ (s:ℝ) / k := by
  have he : (∑ i : Fin k, i.val) * 2 = k*(k-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id_mul_two]
  have hc := RestrictedImage.double_count d c
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hw' : (k:ℝ) ≤ (d:ℝ)+2 := by exact_mod_cast hw
  have hs' : ((d+2:ℕ):ℝ)*k ≤ s + (((∑ i : Fin k, i.val):ℕ):ℝ) +
      (if c then (1:ℝ) else 0) := by
    cases c <;> simp at hs ⊢ <;> norm_cast
  have he' := congrArg (Nat.cast (R:=ℝ)) he
  push_cast [Nat.cast_sub hk] at he' hc hs'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ ((d:ℝ)+2)*k - 2*(if c then (1:ℝ) else 0) := by
    have hd := Nat.cast_nonneg (α:=ℝ) d
    split <;> nlinarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw') hp,
    mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ d+2 by positivity),
    congrArg (fun a : ℝ => a*((d:ℝ)+2)) he',congrArg (fun a : ℝ => a*k) hc]

lemma interior (c : Bool) (t : ℝ) (h0 : t ≠ 0) (h2 : t ≠ 2) :
    gamma (fromRows (PLGASeparation.path d c t)) = count d c / ((d:ℝ)+2) := by
  let F := fromRows (PLGASeparation.path d c t)
  have hf (x : Cell d) : PLGASeparation.factor t x ≠ 0 := by
    unfold PLGASeparation.factor PLGAInterpolation.weight
    split_ifs <;> push_cast <;> intro h <;> first | exact h0 (by linarith) | exact h2 (by linarith)
  apply le_antisymm
  · have h := probe_bound F (1 : Matrix (Index d) (Index d) ℝ)
    have he : probe F (1 : Matrix (Index d) (Index d) ℝ) = (PLGASeparation.path d c t)ᵀ := by
      ext i j
      simp [probe,F,fromRows]
    rw [he,rank_transpose,rank_one] at h
    have hv : (PLGASeparation.path d c t).rank ≤ count d c := by
      have hh := (PLGASeparation.three_ranks Unit d c t).2.2
      rw [← hh]
      exact (token Unit (PLGASeparation.path d c t)).rank_submatrix_le
        (fun p : Cell d => (((),p.1),((),p.2))) id
    rw [le_div_iff₀ (by positivity)]
    simpa [Index,F] using h.trans (Nat.cast_le.mpr hv)
  · obtain ⟨U,hu,e⟩ := gamma_mem F
    obtain ⟨X,hx⟩ := matrix_for U
    have hr : X.rank = finrank ℝ U := by rw [← finrank_range_mulVecLin,hx]
    have hw := X.rank_le_card_height
    rw [hr] at hw
    simp only [Index,Fintype.card_fin] at hw
    change _ ≤ gamma F
    rw [e,← hx,← probe_span, finrank_span_range_col,finrank_range_mulVecLin,hr]
    apply arithmetic c hu hw
    unfold F
    rw [PLGASeparation.path_scale]
    exact dimension _ hf c X hr

lemma row_injective (c : Bool) (f : Cell d → ℝ) (a : Index d)
    (ha : ∀ j, f (a,j) ≠ 0) :
    Function.Injective (fromRows (scaleRows d c f) a).mulVecLin := by
  suffices ∀ v, fromRows (scaleRows d c f) a *ᵥ v = 0 → v = 0 by
    intro x y h
    exact sub_eq_zero.mp (this (x-y) (by rw [mulVec_sub,sub_eq_zero];exact h))
  intro v hv
  have he (i : Index d) (hi : i ≠ a) : v i = 0 := by
    have step (j : Index d) :
        scaleRows d c f (a,j) (i,a) - scaleRows d c f (a,j) (i,i) =
          if j = i then f (a,i)/2 else 0 := by
      by_cases hj : j=i <;> simp [scaleRows,diagonal_mul,polar,Ne.symm hi,hj]
      ring
    have hh := sub_eq_zero.mpr ((congrFun hv (i,a)).trans (congrFun hv (i,i)).symm)
    simp only [mulVec,dotProduct,fromRows,of_apply,← sum_sub_distrib,← sub_mul,step,
      ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at hh
    exact (mul_eq_zero.mp hh).resolve_left (div_ne_zero (ha i) (by norm_num))
  funext i
  by_cases hi : i = a
  · subst i
    obtain ⟨j,hj⟩ := exists_ne a
    have sub (o : Cell d) : scaleRows d c f (a,a) o * v a = 0 := by
      have hh := congrFun hv o
      simp only [mulVec,dotProduct,fromRows,of_apply,Pi.zero_apply] at hh
      rw [sum_eq_single a (fun b _ h => by rw [he b h,mul_zero]) (by simp)] at hh
      exact hh
    have h := sub_eq_zero.mpr ((sub (a,a)).trans (sub (a,j)).symm)
    have h' : scaleRows d c f (a,a) (a,a) - scaleRows d c f (a,a) (a,j) = f (a,a) := by
      simp [scaleRows,diagonal_mul,polar,Ne.symm hj]
      ring
    rw [← sub_mul,h'] at h
    exact (mul_eq_zero.mp h).resolve_left (ha a)
  · exact he i hi

/-- One injective slice gives the lower bound. A single supported column attains it. -/
lemma endpoint (c : Bool) (f : Cell d → ℝ) (a : Index d)
    (ha : ∀ j, f (a,j) ≠ 0) (hb : ∀ j, j ≠ a → f (j,a) = 0) :
    gamma (fromRows (scaleRows d c f)) = 1 := by
  let F := fromRows (scaleRows d c f)
  apply le_antisymm
  · let X : Matrix (Index d) Unit ℝ := Matrix.of fun i _ => if i=a then 1 else 0
    have hx : X ≠ 0 := by
      intro hx
      have h := congrArg (fun M : Matrix (Index d) Unit ℝ => M a ()) hx
      simp [X] at h
    have hr : X.rank = 1 := le_antisymm
      (by simpa using X.rank_le_card_width) (rank_pos X hx)
    have he : probe F X = vecMulVec (fun o => scaleRows d c f (a,a) o)
        (fun p : Index d × Unit => if p.1=a then 1 else 0) := by
      ext o ⟨i,u⟩
      by_cases hi : i=a
      · simp [probe,F,fromRows,Matrix.mul_apply,X,mul_ite,hi,vecMulVec]
      · simp [probe,F,fromRows,Matrix.mul_apply,X,mul_ite,hi,vecMulVec]
        rw [scaleRows, diagonal_mul,hb i hi,zero_mul]
    have h := probe_bound F X
    rw [he,hr,Nat.cast_one,mul_one] at h
    apply h.trans
    rw [← Nat.cast_one (R:=ℝ)]
    exact Nat.cast_le.mpr (rank_vecMulVec_le _ _)
  · apply lower
    intro U
    rw [one_mul]
    let g := (F a).mulVecLin.comp U.subtype
    have hi : Function.Injective g := (row_injective c f a ha).comp U.subtype_injective
    have hh : LinearMap.range g ≤ outputs F U := by
      rintro _ ⟨u,rfl⟩
      exact out_mem F a u.property
    exact_mod_cast (LinearMap.finrank_range_of_inj hi).symm.le.trans (Submodule.finrank_mono hh)

end Path

/-- The two oriented triangles are the only exceptional real parameters for expansion. -/
theorem path_expansion (d : ℕ) (c : Bool) (t : ℝ) :
    gamma (fromRows (PLGASeparation.path d c t)) =
      if t = 0 ∨ t = 2 then 1 else count d c / ((d:ℝ)+2) := by
  split
  next h =>
    rcases h with rfl | rfl
    · simpa [PLGASeparation.path,realForm] using triangular_expansion d c
    · rw [PLGASeparation.path_scale]
      let a : Index d := Fin.last (d+1)
      apply Path.endpoint c _ a
      · intro i
        have hn : ¬a < i := not_lt.mpr (Fin.le_last i)
        simp [PLGASeparation.factor,PLGAInterpolation.weight,hn]
        split <;> norm_num
      · intro i hi
        have hl : i < a := lt_of_le_of_ne (Fin.le_last i) hi
        simp [PLGASeparation.factor,PLGAInterpolation.weight,hl]
        norm_num
  next h => exact Path.interior c t (fun e => h (.inl e)) (fun e => h (.inr e))

/-- The root rate allows finite-power exceptions and uses a nonempty token alphabet. -/
theorem path_rate (d : ℕ) (c : Bool) (t : ℝ) (T : Type) [Fintype T] [Nonempty T] :
    rate (minimum (fromRows (PLGASeparation.path d c t)) T)
      (if t = 0 ∨ t = 2 then (d:ℝ)+2 else ((d:ℝ)+2)^2 / count d c) := by
  have hp : 0 < (count d c:ℝ) := by exact_mod_cast positive d c
  have h : 0 < gamma (fromRows (PLGASeparation.path d c t)) := by
    rw [path_expansion]; split <;> positivity
  have hr := (field_rate _ T h).2
  rw [path_expansion] at hr
  simp only [Index,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at hr
  split_ifs at hr ⊢
  · simpa using hr
  · simpa only [div_div_eq_mul_div,sq] using hr

end BilinearRates
