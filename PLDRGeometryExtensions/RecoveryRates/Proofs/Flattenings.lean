module
public import Proofs.Triangular

@[expose] public section
noncomputable section
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

def scaleRows (d : ℕ) (c : Bool) (f : Cell d → ℝ) :=
  diagonal f * (polar d c).map (Rat.castHom ℝ)

def flip (X : Matrix (I × I) O ℝ) := X.submatrix Prod.swap id

def side (X : Matrix (I × I) O ℝ) : Matrix I (I × O) ℝ :=
  Matrix.of fun x p => X (x,p.1) p.2

lemma probe (c : Bool) (f : Cell d → ℝ) (i j : Index d) (hij : i ≠ j) (k : Index d) :
    scaleRows d c f (k,j) (i,j) - scaleRows d c f (k,j) (i,i) =
      if k=i then f (i,j)/2 else 0 := by
  by_cases h : k=i
  · subst k
    simp [scaleRows,diagonal_mul,polar,Ne.symm hij];ring
  · simp [scaleRows,diagonal_mul,polar,h,Ne.symm hij]

lemma diagonal_probe (c : Bool) (f : Cell d → ℝ) (hf : ∀ i, f (i,i) = 1)
    (i j : Index d) (hij : i ≠ j) :
    scaleRows d c f (i,i) (i,i) - scaleRows d c f (i,i) (i,j) = 1 := by
  simp [scaleRows,diagonal_mul,polar,hij,hf]

lemma separate (c : Bool) (f : Cell d → ℝ) (hf : ∀ i, f (i,i) = 1)
    (v : Index d → ℝ) (h : ∀ j o, ∑ k, scaleRows d c f (k,j) o * v k = 0) :
    ∀ i, v i = 0 := by
  have h0 (i j : Index d) (hij : i ≠ j) : f (i,j) * v i = 0 := by
    have ht := sub_eq_zero.mpr ((h j (i,j)).trans (h j (i,i)).symm)
    rw [← sum_sub_distrib] at ht
    simp only [← sub_mul,probe c f i j hij,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at ht
    linarith
  intro i
  have hi (o : Cell d) : scaleRows d c f (i,i) o * v i = 0 := by
    have ht := h i o
    rw [sum_eq_single i] at ht
    · exact ht
    · intro k _ hk;rw [scaleRows,diagonal_mul,mul_right_comm,h0 k i hk,zero_mul]
    · simp
  obtain ⟨j,hj⟩ := exists_ne i
  have hh := sub_eq_zero.mpr ((hi (i,i)).trans (hi (i,j)).symm)
  rw [← sub_mul,diagonal_probe c f hf i j hj.symm,one_mul] at hh
  exact hh

lemma side_full (T : Type) [DecidableEq T] [Fintype T] (c : Bool)
    (f : Cell d → ℝ) (hf : ∀ i, f (i,i) = 1) :
    (side (token T (scaleRows d c f))).rank = Fintype.card T * (d+2) := by
  let M := side (token T (scaleRows d c f))
  have hi : Function.Injective Mᵀ.mulVecLin := by
    suffices ∀ x, Mᵀ *ᵥ x = 0 → x = 0 by
      intro x y h
      exact sub_eq_zero.mp (this (x-y) (by rw [mulVec_sub,sub_eq_zero];exact h))
    intro x hx
    ext ⟨t,i⟩
    refine separate c f hf (fun j => x (t,j)) ?_ i
    intro j o
    simpa [M,side,token,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul] using
      congrFun hx ((t,j),o)
  change M.rank = _
  rw [← rank_transpose,← finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_prod]
  simp [Index]

omit [Fintype T] in
lemma flip_scale (c : Bool) (f : Cell d → ℝ) :
    flip (token T (scaleRows d c f)) = token T (scaleRows d c (f ∘ Prod.swap)) := by
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩ a
  simp [flip,token,scaleRows,diagonal_mul,polar_symmetric d c y x,eq_comm]

lemma output_cap (T : Type) [Fintype T] [DecidableEq T] (c : Bool) (f : Cell d → ℝ) :
    (token T (scaleRows d c f)).rank ≤ count d c := by
  obtain ⟨U,V,e⟩ := polar_factor d c
  rw [scaleRows,e,Matrix.map_mul,← Matrix.mul_assoc,tok_out]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp only [slots,count,le_refl]

lemma sym_rank (d : ℕ) (c : Bool) :
    count d c ≤ ((polar d c).map (Rat.castHom ℝ)).rank := by
  obtain ⟨U,V,h⟩ := base_extract d c
  let φ := Rat.castHom ℝ
  have h1 := congrArg (fun M => M.map φ) h
  simp only [Matrix.map_mul] at h1
  choose a ha using (fun p : Slot d c => Sym2.mk_surjective p.val)
  let M := (asRat (flat (block d c))).map φ
  have he : M.submatrix a id = 1 := by
    ext i j
    have h' : s((a i).1,(a i).2) = i.val := ha i
    simp [M,block,flat,φ,asRat,h',Matrix.one_apply,Subtype.val_inj,apply_ite]
  have hr := rank_submatrix_le M a id
  unfold M at hr
  rw [he,h1,rank_one] at hr
  simpa only [slots,count] using (hr.trans (rank_mul_le_left _ _)).trans (rank_mul_le_right _ _)

def path (d : ℕ) (c : Bool) (t : ℝ) :=
  t • (polar d c).map (Rat.castHom ℝ) + (1-t) • (triangular d c).map (Rat.castHom ℝ)

def factor (t : ℝ) (x : Cell d) := t + (1-t) * weight x

lemma path_scale (d : ℕ) (c : Bool) (t : ℝ) :
    path d c t = scaleRows d c (factor t) := by
  ext i o; simp [path,scaleRows,diagonal_mul,factor,triangular];ring

lemma path_pair (d : ℕ) (c : Bool) (t : ℝ) (i j : Index d) (a : Cell d) :
    path d c t (i,j) a + path d c t (j,i) a = 2*((polar d c (i,j) a):ℝ) := by
  rw [path_scale]
  rcases lt_trichotomy i j with h|h|h
  · simp [scaleRows,diagonal_mul,factor,weight,h,not_lt.mpr h.le,h.ne.symm,polar_symmetric d c j i];ring
  · subst j; simp [scaleRows,diagonal_mul,factor,weight];ring
  · simp [scaleRows,diagonal_mul,factor,weight,h,not_lt.mpr h.le,h.ne.symm,polar_symmetric d c j i];ring

lemma output_floor (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (d : ℕ) (c : Bool) (t : ℝ) :
    count d c ≤ (token T (path d c t)).rank := by
  obtain ⟨u⟩ := ‹Nonempty T›
  let L : Matrix (Cell d) ((T × Index d) × (T × Index d)) ℝ :=
    Matrix.of fun p q => ((if q = ((u,p.1),(u,p.2)) then 1 else 0) +
      (if q = ((u,p.2),(u,p.1)) then 1 else 0))/2
  have he : L * token T (path d c t) = (polar d c).map (Rat.castHom ℝ) := by
    ext ⟨i,j⟩ a
    simp only [L,Matrix.mul_apply,Matrix.of_apply,div_mul_eq_mul_div,add_mul,ite_mul,
      one_mul,zero_mul,← sum_div,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    simp [token,path_pair]
  exact (sym_rank d c).trans (he ▸ rank_mul_le_right L (token T (path d c t)))

theorem three_ranks (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d : ℕ) (c : Bool) (t : ℝ) :
    let F := token T (path d c t)
    (side F).rank = Fintype.card T * (d+2) ∧
    (side (flip F)).rank = Fintype.card T * (d+2) ∧ F.rank = count d c := by
  have hf (i : Index d) : factor t (i,i) = 1 := by simp [factor,weight]
  dsimp only
  refine ⟨?_,?_,le_antisymm ?_ (output_floor T d c t)⟩
  · rw [path_scale];exact side_full T c _ hf
  · rw [path_scale,flip_scale];exact side_full T c _ hf
  · rw [path_scale];exact output_cap T c _

def value (X : Matrix (I × I) O ℝ) (x y : I → ℝ) (o : O) :=
  ∑ i, ∑ j, x i * y j * X (i,j) o

theorem same_diagonal (T : Type) [Fintype T] [DecidableEq T] (d : ℕ) (c : Bool) (t : ℝ)
    (x : T × Index d → ℝ) : value (token T (path d c t)) x x =
      value (token T ((polar d c).map (Rat.castHom ℝ))) x x := by
  funext a
  unfold value
  have he : (∑ i, ∑ j, x i * x j * token T (path d c t) (i,j) a) =
      ∑ i, ∑ j, x i * x j * token T (path d c t) (j,i) a := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (x _) (x _)]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => rhs; rw [he]
  simp only [mul_sum,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  rintro ⟨s,i⟩ _
  apply sum_congr rfl
  rintro ⟨u,j⟩ _
  by_cases h : s=u
  · subst s; simp [token,path_pair];ring
  · simp [token,h,Ne.symm h]

theorem symmetry_iff (T : Type) [DecidableEq T] [Nonempty T] (d : ℕ) (c : Bool) (t : ℝ) :
    flip (token T (path d c t)) = token T (path d c t) ↔ t = 1 := by
  obtain ⟨u⟩ := ‹Nonempty T›
  rw [path_scale,flip_scale]
  constructor
  · intro h
    have hp (j : Index d) : scaleRows d c (factor t ∘ Prod.swap) (0,1) (0,j) =
        scaleRows d c (factor t) (0,1) (0,j) := by
      simpa [token] using congrArg (fun M => M ((u,0),(u,1)) (0,j)) h
    have hx := probe c (factor t ∘ Prod.swap) (0 : Index d) 1 zero_ne_one 0
    rw [hp,hp,probe c (factor t) 0 1 zero_ne_one] at hx
    have h01 : (0 : Index d) < 1 := by exact Fin.zero_lt_one
    simp [factor,weight,h01] at hx
    linarith
  · rintro rfl
    have he : (factor 1 ∘ Prod.swap : Cell d → ℝ) = factor 1 := by ext; simp [factor]
    rw [he]

end PLGASeparation
