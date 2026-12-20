module
public import Proofs.Flattenings

@[expose] public section
noncomputable section
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

def word {R : Type} [CommSemiring R] (X : Matrix (I × I) O R) (N : ℕ) :
    Matrix ((Fin N → I) × (Fin N → I)) (Fin N → O) R :=
  Matrix.of fun z a => ∏ i, X (z.1 i,z.2 i) (a i)

def possible (T : Type) [Fintype T] [DecidableEq T] (d : ℕ) (c : Bool) (t : ℝ) (N m : ℕ) : Prop :=
  ∃ (A : Fin m → Matrix (T × W d N) (T × W d N) ℝ)
    (B : Matrix (T × W d N) (T × W d N) ℝ)
    (L : Fin m → Matrix (Outputs d N) (W d N × W d N) ℝ),
    converts (token T (word (path d c t) N)) A B L

lemma path_lower [Nonempty T] {t : ℝ} (h : possible T d c t N m) :
    ceiling d c N ≤ m := by
  obtain ⟨A,B,L,h⟩ := h
  obtain ⟨U,V,e⟩ := polar_factor d c
  let φ := Rat.castHom ℝ
  let D : Matrix (Cell d) (Slot d c) ℝ := Matrix.diagonal (factor t) * (U.map φ)
  let Y := (powerOut V N).map φ
  have hf : word (path d c t) N = word D N * Y := by
    rw [path_scale,scaleRows,e,Matrix.map_mul,← Matrix.mul_assoc]
    change word (D * V.map φ) N = _
    ext ⟨x,y⟩ a
    simp only [word,powerOut,Matrix.of_apply,Matrix.mul_apply,Matrix.map_apply,map_prod,
      Fintype.prod_sum,prod_mul_distrib,Y]
  let X (j : Fin m) := kronecker (A j) B * token T (word D N)
  have r := output_bound X (fun j => Y * L j) (by
    rw [converts,hf,tok_out] at h
    simpa only [X,goal,Matrix.mul_assoc] using h)
  rw [ceiling_le]
  simpa only [W,Fintype.card_fun,Fintype.card_fin,Index,slots,count] using r

def test {K : Type} [CommSemiring K] (A : J → Matrix I I K)
    (B : Matrix I I K) (L : J → Matrix O (I × I) K) (F : Matrix (I × I) O K) :=
  ∑ j, kronecker (A j) B * F * L j

lemma test_map {K R : Type} [CommSemiring K] [CommSemiring R]
    (φ : K →+* R) (A : J → Matrix I I K) (B : Matrix I I K)
    (L : J → Matrix O (I × I) K) (F : Matrix (I × I) O K) :
    (test A B L F).map φ = test (fun j => (A j).map φ) (B.map φ)
      (fun j => (L j).map φ) (F.map φ) := by
  ext i j;simp [test,Matrix.mul_apply,Matrix.sum_apply]

lemma correct (T : Type) [Fintype T] [DecidableEq T] {t : ℝ}
    (A : Fin m → Matrix (W d N) (W d N) ℝ) (B : Matrix (W d N) (W d N) ℝ)
    (L : Fin m → Matrix (Outputs d N) (W d N × W d N) ℝ)
    (he : (test A B L (word (path d c t) N)).det ≠ 0) :
    possible T d c t N m := by
  let M := test A B L (word (path d c t) N)
  have e : (∑ j,kronecker (A j) B * word (path d c t) N * (L j * M⁻¹)) = 1 := by
    simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul]
    exact Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr he)
  refine ⟨fun j => kronecker (1 : Matrix T T ℝ) (A j),
    kronecker (1 : Matrix T T ℝ) B,fun j => L j * M⁻¹,?_⟩
  have et := congrArg (token T) e
  rw [tok_sum] at et
  rw [converts,goal,← et]
  exact sum_congr rfl fun j _ => by rw [tok_out,tok_in]

open Polynomial

def curve (d : ℕ) (c : Bool) : Matrix (Cell d) (Cell d) ℝ[X] :=
  Matrix.of fun x o => X * C ((polar d c x o):ℝ) + (1-X) * C ((triangular d c x o):ℝ)

lemma curve_eval (d N : ℕ) (c : Bool) (t : ℝ) :
    (word (curve d c) N).map (evalRingHom t) = word (path d c t) N := by
  ext z a
  simp only [word,Matrix.map_apply,Matrix.of_apply,map_prod]
  apply prod_congr rfl
  intro i _
  simp [curve,path];ring

lemma generic_det (d N : ℕ) (c : Bool) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ p : ℝ[X], p.eval 1 = 1 ∧ ∀ t, p.eval t ≠ 0 →
      ∀ (T : Type) [Fintype T] [DecidableEq T], possible T d c t N (ceiling d c N) := by
  have hr := ((integerAllPowers d N hd hN c _ Unit).2).mpr (le_refl (ceiling d c N))
  obtain ⟨A,B,L,h⟩ := feature hr
  let φ := Rat.castHom ℝ
  let A' := fun j => (asRat (A j)).map φ
  let B' := (asRat B).map φ
  let L' := fun j => (asRat (L j)).map φ
  let C' : ℝ →+* ℝ[X] := Polynomial.C
  let M := test (fun j => (A' j).map C') (B'.map C')
    (fun j => (L' j).map C') (word (curve d c) N)
  have he (t : ℝ) : M.det.eval t = (test A' B' L' (word (path d c t) N)).det := by
    change evalRingHom t M.det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    unfold M
    rw [test_map,curve_eval]
    simp [C',Matrix.map_map,Function.comp_def]
  refine ⟨M.det,?_,?_⟩
  · have hx : word (path d c 1) N = (powerMat (polar d c) N).map φ := by
      ext x o; simp [path,word,powerMat,φ]
    have eq : test (fun j => asRat (A j)) (asRat B) (fun j => asRat (L j))
        (powerMat (polar d c) N) = 1 := h
    rw [he,hx,show test A' B' L' ((powerMat (polar d c) N).map φ) = _ from
      (test_map φ _ _ _ _).symm,eq,Matrix.map_one _ (by simp) (by simp),Matrix.det_one]
  · intro t ht T _ _
    rw [he] at ht
    exact correct T A' B' L' ht

lemma enlarge {t : ℝ} {k : ℕ} (h : possible T d c t N k) (hk : k ≤ m) : possible T d c t N m := by
  induction m, hk using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨A,B,L,he⟩ := ih
    refine ⟨Fin.cases 0 A,B,Fin.cases 0 L,?_⟩
    simpa [converts,Fin.sum_univ_succ] using he

theorem generic (d N : ℕ) (c : Bool) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ t ∉ S, ∀ (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
      (m : ℕ), possible T d c t N m ↔ ceiling d c N ≤ m := by
  classical
  obtain ⟨p,hp,h⟩ := generic_det d N c hd hN
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  refine ⟨↑p.roots.toFinset,finite_toSet _,?_⟩
  intro t ht T _ _ _ m
  have he : p.eval t ≠ 0 := by simpa [Polynomial.mem_roots hn,Polynomial.IsRoot] using ht
  exact ⟨path_lower,fun hm => enlarge (h t he T) hm⟩

theorem simultaneous (d : ℕ) (c : Bool) (hd : 1 ≤ d) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S, ∀ (N : ℕ), 1 ≤ N →
      ∀ (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (m : ℕ),
        possible T d c t N m ↔ ceiling d c N ≤ m := by
  choose S hS he using fun n => generic d (n+1) c hd (Nat.succ_pos _)
  refine ⟨⋃ n,S n,Set.countable_iUnion (fun n => (hS n).countable),?_⟩
  intro t ht N hn
  cases N with
  | zero => omega
  | succ n => exact he n t (fun h => ht (Set.mem_iUnion.mpr ⟨_,h⟩))

end PLGASeparation
