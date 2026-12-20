module
public import Proofs.Generic
public import Proofs.Operator

@[expose] public section
noncomputable section
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

def wt (x : W d N) := ∑ i, if x i = 0 then 0 else 1
def R (d N q : ℕ) := ∑ j ∈ range q, N.choose j * (d+1)^j

lemma rec_R (d N q : ℕ) : R d (N+1) (q+1) = R d N (q+1) + (d+1)*R d N q := by
  unfold R
  rw [sum_range_succ',sum_range_succ',mul_sum]
  simp only [Nat.choose_succ_succ',pow_succ,add_mul,Nat.choose_zero_right,pow_zero,mul_one]
  simp only [sum_add_distrib]
  have e : (∑ x ∈ range q, N.choose x * ((d+1)^x*(d+1))) =
      ∑ x ∈ range q, (d+1)*(N.choose x*(d+1)^x) := sum_congr rfl fun _ _ => by ring
  rw [e];simp only [add_mul,sum_add_distrib];omega

lemma words_count (d N q : ℕ) : (∑ x : W d N, if wt x < q then 1 else 0) = R d N q := by
  induction N generalizing q with
  | zero =>
    cases q with
    | zero => simp [R]
    | succ q => simp [R,wt,sum_range_succ']
  | succ n ih =>
    cases q with
    | zero => simp [R]
    | succ q =>
      rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Index d)),Fintype.sum_prod_type]
      have e (a : Index d) (x : W d n) : wt (Fin.cons a x : W d (n+1)) =
          (if a = 0 then 0 else 1) + wt x := by
        simp [wt,Fin.sum_univ_succ]
      have inner (a : Index d) :
          (∑ x : W d n, if wt (Fin.cons a x : W d (n+1)) < q+1 then 1 else 0) =
            if a = 0 then R d n (q+1) else R d n q := by
        by_cases ha : a = 0
        · simp only [e,ha,ite_true,zero_add,ih]
        · simp only [e,ha,ite_false,show ∀ k, 1+k < q+1 ↔ k < q by omega,ih]
      change (∑ a : Index d, ∑ x : W d n, if wt (Fin.cons a x : W d (n+1)) < q+1
        then 1 else 0) = _
      simp_rw [inner]
      rw [rec_R,← add_sum_erase univ _ (mem_univ (0 : Index d))]
      simp only [ite_true]
      congr 1
      rw [sum_congr rfl (g:=fun _ => R d n q) (fun i hi => ite_eq_right (mem_erase.mp hi).1)]
      simp [Index,card_erase_of_mem]

lemma proj_bound (i : Index d) (c : Bool) :
    ∑ j, ((projected d c i j : ℚ):ℝ)^2 ≤ 1 := by
  cases c
  · simp [projected,ite_pow,apply_ite]
  · let D : ℝ := d+2
    have hd : 0 < D := by unfold D; positivity
    have he : (∑ j, ((projected d true i j : ℚ):ℝ)^2) = 1 - 1/D := by
      have he' (j : Index d) : ((projected d true i j : ℚ):ℝ)^2 =
          (if i=j then 1-2/D else 0) + (1/D)^2 := by
        by_cases h : i=j <;> simp [projected,h,D]
        field_simp
        ring
      simp only [he',sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
      rw [show (Fintype.card (Index d):ℝ) = D by simp [Index,D]]
      field_simp;ring
    rw [he];exact sub_le_self _ (by positivity)

lemma letter_bound (c : Bool) (t : ℝ) (x : Index d) :
    ∑ o, (path d c t (x,0) o)^2 ≤ if x=0 then 1 else t^2/2 := by
  have p (i j : Index d) : path d c t (x,0) (i,j) =
      if x=0 then (if i=0 then (projected d c 0 j:ℝ) else 0)
      else (if i=x then t/2*(projected d c 0 j:ℝ) else 0) +
        (if i=0 then t/2*(projected d c x j:ℝ) else 0) := by
    rw [path_scale,scaleRows,diagonal_mul]
    by_cases h : x = 0
    · subst x; by_cases hi : i=0 <;> simp [factor,weight,polar,projected,hi,Ne.symm]
    · have hn : ¬x < 0 := by simp
      simp [factor,weight,polar,projected,h,hn,show x=i ↔ i=x from eq_comm,
        show (0:Index d)=i ↔ i=0 from eq_comm]
      split_ifs <;> push_cast <;> ring
  rw [Fintype.sum_prod_type_right]
  simp only [p]
  by_cases h : x=0
  · simpa [h,ite_pow] using proj_bound (0 : Index d) c
  have hh (i j : Index d) :
      ((if i=x then t/2*(projected d c 0 j:ℝ) else 0) +
        (if i=0 then t/2*(projected d c x j:ℝ) else 0))^2 =
      (if i=x then (t/2)^2*(projected d c 0 j:ℝ)^2 else 0) +
        (if i=0 then (t/2)^2*(projected d c x j:ℝ)^2 else 0) := by
    by_cases hi : i=x
    · subst i; simp [h,mul_pow]
    · simp [hi,ite_pow,mul_pow]
  simp only [h,ite_false,hh,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (proj_bound (0 : Index d) c) (sq_nonneg (t/2)),
    mul_le_mul_of_nonneg_left (proj_bound x c) (sq_nonneg (t/2))]

open PLGACompression

lemma word_bound (c : Bool) (t : ℝ) (x : W d N) :
    (∑ o, (word (path d c t) N (x,0) o)^2) ≤ (t^2/2)^(wt x) := by
  simp only [word,Matrix.of_apply,Pi.zero_apply,← prod_pow]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin N => Cell d)
    (fun i o => path d c t (x i,0) o ^ 2),wt,← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  intro i _
  have h := letter_bound c t (x i)
  split <;> rename_i hi <;> simpa [hi] using h

lemma truncate (c : Bool) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (u : T) (d N q : ℕ) :
    let X := fixY (token T (word (path d c t) N)) (Pi.single (u,0) 1)
    ∃ Y : Matrix (T × W d N) (Outputs d N) ℝ, Y.rank ≤ R d N q ∧
      mass (X-Y) ≤ (((d+2)^N:ℕ) - (R d N q:ℝ)) * (t^2/2)^q := by
  classical
  intro X
  let s : Finset (W d N) := univ.filter fun x => wt x < q
  have hs : s.card = R d N q := by
    simpa [s,← sum_filter] using words_count d N q
  let Y : Matrix (T × W d N) (Outputs d N) ℝ :=
    Matrix.of fun i o => if i.2 ∈ s then X i o else 0
  refine ⟨Y,?_,?_⟩
  · refine (row_bound _ ({u} ×ˢ s) ?_).trans (by simp [hs])
    rintro ⟨v,x⟩ hx o
    by_cases hv : v=u
    · subst v; have hn : x ∉ s := by simpa using hx
      simp [Y,hn]
    · simp [Y,X,basis_eval,hv]
  · let b := (t^2/2)^q
    have hper (x : W d N) :
        (∑ v, ∑ o, ((X-Y) (v,x) o)^2) ≤ if x ∈ sᶜ then b else 0 := by
      by_cases hx : x ∈ s
      · simp [hx,Y]
      simp only [Y,Matrix.sub_apply,of_apply,hx,ite_false,sub_zero,mem_compl,not_false_eq_true,ite_true]
      rw [sum_eq_single u]
      · have hn : q ≤ wt x := by simpa [s] using hx
        have hu : t^2/2 ≤ 1 := by nlinarith
        simp only [X,basis_eval,of_apply,ite_true]
        exact (word_bound c t x).trans (pow_le_pow_of_le_one (by positivity) hu hn)
      · intro v _ hv;simp [X,basis_eval,hv]
      · simp
    unfold mass
    rw [sum_comm,Fintype.sum_prod_type_right]
    apply le_trans (sum_le_sum (fun x _ => hper x))
    rw [← sum_filter,show univ.filter (fun x => x ∈ sᶜ) = sᶜ by ext; simp,
      sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _),hs]
    simp [b,W,Index]

end PLGASeparation
