module
public import Proofs.FixSecond
public import SpectralCore.Cutoff

@[expose] public section
noncomputable section
namespace PLGASeparation
open Matrix Finset Filter Topology
open IntegralSlices PLGAInterpolation
variable {I J O T : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype T] [DecidableEq T]
  {d N m : ℕ} {c : Bool}

def readout (d : ℕ) : Matrix (Cell d) (Index d) ℤ :=
  Matrix.of fun p j => (if p = (0,j) then 1 else 0) - (if p = (0,1) then 1 else 0) +
    (if p = (1,0) then 1 else 0) - (if p = (1,1) then 1 else 0)

lemma readout_one (c : Bool) (y j : Index d) :
    (triangular d c * asRat (readout d)) (0,y) j = if y = j then 1 else 0 := by
  have hn : (1 : Index d) ≠ 0 := one_ne_zero
  have hf (i k l : Index d) :
      triangular d c (0,y) (i,k) - triangular d c (0,y) (i,l) =
        reflectUnit (0,y) i k - reflectUnit (0,y) i l := by
    rw [triangular_entry,triangular_entry,Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
    simp [projected,mul_sub,mul_ite,sum_sub_distrib]
  have hr : (triangular d c * asRat (readout d)) (0,y) j =
      (triangular d c (0,y) (0,j) - triangular d c (0,y) (0,1)) +
      (triangular d c (0,y) (1,0) - triangular d c (0,y) (1,1)) := by
    simp [Matrix.mul_apply,asRat,readout,mul_add,mul_sub,mul_ite,sum_add_distrib,sum_sub_distrib]
    ring
  rw [hr,hf,hf]
  simp [reflectUnit,hn.symm]

lemma readout_all (c : Bool) (y j : W d N) :
    (powerMat (triangular d c) N * asRat (tensor (readout d) N)) (0,y) j =
      if y = j then 1 else 0 := by
  have hh : asRat (tensor (readout d) N) = powerOut (asRat (readout d)) N := by
    ext i k; simp [tensor,powerOut,asRat]
  rw [hh,← power_out,powerMat,of_apply]
  simp only [Pi.zero_apply,readout_one]
  by_cases h : y = j
  · subst y;simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def integerMaps (T : Type) [Fintype T] [DecidableEq T] (X : Matrix (Cell d) (Cell d) ℚ)
    (N m : ℕ) : Prop :=
  ∃ (A : Fin m → Matrix (T × W d N) (T × W d N) ℤ)
    (B : Matrix (T × W d N) (T × W d N) ℤ)
    (L : Fin m → Matrix (Outputs d N) (W d N × W d N) ℤ),
    (∑ j, kronecker (asRat (A j)) (asRat B) * token T (powerMat X N) *
      asRat (L j)) = token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℚ)

lemma triangular_upper (T : Type) [Fintype T] [DecidableEq T] (c : Bool)
    (h : (d+2)^N ≤ m) : integerMaps T (triangular d c) N m := by
  have hc : Fintype.card (W d N) ≤ Fintype.card (Fin m) := by simpa [W,Index] using h
  let e := Function.Embedding.nonempty_of_card_le hc |>.some
  let I := W d N
  let R := tensor (readout d) N
  let A (a : Fin m) : Matrix I I ℤ := Matrix.of fun x k => if e x = a ∧ k = 0 then 1 else 0
  let L (a : Fin m) : Matrix (Outputs d N) (I × I) ℤ :=
    Matrix.of fun o p => if e p.1 = a then R o p.2 else 0
  have heq : (∑ a, kronecker (asRat (A a)) (1 : Matrix I I ℚ) *
      powerMat (triangular d c) N * asRat (L a)) = 1 := by
    ext ⟨x,y⟩ ⟨p,q⟩
    rw [Matrix.sum_apply,sum_eq_single (e x)]
    · by_cases hx : p = x
      · subst p
        simpa [A,L,R,asRat,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
          ite_mul,mul_ite] using readout_all c y q
      · simp [A,L,asRat,Matrix.mul_apply,hx,Matrix.one_apply,Ne.symm hx]
    · intro a _ ha
      have hz : ∀ k, A a x k = 0 := by simp [A,Ne.symm ha]
      simp [Matrix.mul_apply,asRat,hz]
    · simp
  refine ⟨fun a => kronecker (1 : Matrix T T ℤ) (A a),1,L,?_⟩
  have ht := congrArg (token T) heq
  rw [tok_sum] at ht
  rw [← ht]
  apply sum_congr rfl
  intro a _
  rw [tok_out,tok_in,rat_kronecker,kron_rat_one,kron_rat_one]
  simp [kronecker]

lemma integerMaps.real {X : Matrix (Cell d) (Cell d) ℚ}
    (h : integerMaps T X N m) : feasible ℝ T X N m := by
  obtain ⟨A,B,L,e⟩ := h
  let φ := Rat.castHom ℝ
  refine ⟨fun j => (asRat (A j)).map φ, (asRat B).map φ,fun j => (asRat (L j)).map φ,?_⟩
  ext ⟨⟨s,x⟩,⟨t,y⟩⟩ a
  simpa [token,φ,apply_ite,Matrix.mul_apply,Matrix.sum_apply,Matrix.one_apply,
    Fintype.sum_prod_type] using congrArg (fun M => φ (M ((s,x),(t,y)) a)) e

lemma row_bound (X : Matrix I J ℝ) (s : Finset I) (h : ∀ i ∉ s, ∀ j, X i j = 0) :
    X.rank ≤ s.card := by
  classical
  have he : X = diagonal (fun i => if i ∈ s then (1:ℝ) else 0) * X := by
    ext i j; rw [diagonal_mul]
    by_cases hi : i ∈ s <;> simp [hi,h]
  conv_lhs => rw [he]
  apply (rank_mul_le_left _ _).trans
  rw [rank_diagonal,Fintype.card_subtype];simp

lemma rank_budget (A : Fin m → Matrix I I ℝ) (L : Fin m → Matrix O J ℝ)
    (X : Matrix I O ℝ) :
    (∑ i, A i * X * L i).rank ≤ m * X.rank := by
  suffices ∀ s : Finset (Fin m), (∑ i ∈ s, A i * X * L i).rank ≤ s.card * X.rank by
    simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card*X.rank)]
    refine (PLGASelection.rank_plus _ _).trans (Nat.add_le_add ?_ ih)
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

lemma bottom_zero (x : W d N) (hx : x ≠ 0) (j : Outputs d N) (c : Bool) :
    powerMat (triangular d c) N (x,0) j = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  apply prod_eq_zero (mem_univ i)
  simp [triangular,weight,hi]

theorem endpoint (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (d N m : ℕ) (c : Bool) :
    (feasible ℝ T (triangular d c) N m ↔ (d+2)^N ≤ m) ∧
    (integerMaps T (triangular d c) N m ↔ (d+2)^N ≤ m) := by
  have lo : feasible ℝ T (triangular d c) N m → (d+2)^N ≤ m := by
    rintro ⟨A,B,L,h⟩
    obtain ⟨t⟩ := ‹Nonempty T›
    let X := (powerMat (triangular d c) N).map (Rat.castHom ℝ)
    have hh : converts (token T X) A B L := h
    obtain ⟨y,hy,hB⟩ := hh.preimage (t,0)
    have hr := target_rank y hy
    rw [hh.fix,hB] at hr
    have hs : (fixY (token T X) (Pi.single (t,0) 1)).rank ≤ 1 := by
      rw [basis_eval]
      refine (row_bound _ {(t,0)} ?_).trans (by simp)
      rintro ⟨u,x⟩ hx j
      by_cases hu : u = t
      · subst u
        have hn : x ≠ 0 := by simpa using hx
        simp [X,bottom_zero x hn]
      · simp [hu]
    simpa [W,Index] using (hr.trans (rank_budget _ _ _)).trans (Nat.mul_le_mul_left m hs)
  exact ⟨⟨lo,fun h => (triangular_upper T c h).real⟩,⟨fun h => lo h.real,triangular_upper T c⟩⟩

theorem endpoint64 (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (m : ℕ) :
    (feasible ℝ T (triangular 62 true) 10 m ↔ 2^60 ≤ m) ∧
    (feasible ℝ T (polar 62 true) 10 m ↔ 882 ≤ m) := by
  refine ⟨by rw [(endpoint T 62 10 m true).1];rfl,?_⟩
  have e : blend 62 true (3*0) = polar 62 true := by simp [blend]
  rw [← e,width64 ℝ T 0 (by decide)]
  rfl

end PLGASeparation
