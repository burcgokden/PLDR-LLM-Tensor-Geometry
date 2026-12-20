module

public import RealCore.LargePrime
public import RealCore.FiniteMinimum

/-! A rational two-stage construction for real recovery. The nonzero
integer compression in each block can be inverted over the rationals. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.RationalBlocks
open Matrix Finset RestrictedImage

variable {O I J Q O' I' Q' : Type}

def actRat [Fintype I] [Fintype J] [Fintype O] (V : Slice O I)
    (A : J → Q → I → ℚ) (z : J → O → ℚ) (u : Q) (y : I) : ℚ :=
  ∑ j, ∑ x, A j u x * ∑ o, (V o x y : ℚ) * z j o

def Reaches [Fintype I] [Fintype O] (V : Slice O I) (J Q : Type) [Fintype J] : Prop :=
  ∃ A : J → Q → I → ℚ, ∀ T : Q → I → ℚ, ∃ z : J → O → ℚ,
    ∀ u y, actRat V A z u y = T u y

variable [Fintype I] [Fintype O] [Fintype J] [Fintype I'] [Fintype O']
  {V : Slice O I} {W : Slice O' I'}

theorem Reaches.rows (h : Reaches V J Q) (e : Q' ↪ Q) : Reaches V J Q' := by
  classical
  obtain ⟨A,hA⟩ := h
  refine ⟨fun j u => A j (e u),fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (Function.extend e T 0)
  refine ⟨z,fun u y => ?_⟩
  exact (hz (e u) y).trans (by rw [e.injective.extend_apply])

theorem Reaches.relabel (h : Reaches V J Q) (eo : O ≃ O') (ei : I ≃ I')
    (he : ∀ b x y, W (eo b) (ei x) (ei y) = V b x y) : Reaches W J Q := by
  obtain ⟨A,hA⟩ := h
  refine ⟨fun j u x => A j u (ei.symm x),fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (fun u y => T u (ei y))
  refine ⟨fun j b => z j (eo.symm b),fun u y => ?_⟩
  obtain ⟨y,rfl⟩ := ei.surjective y
  rw [← hz]
  apply sum_congr rfl
  intro j _
  apply (Fintype.sum_equiv ei _ _ ?_).symm
  intro i
  simp only [Equiv.symm_apply_apply]
  congr 1
  apply Fintype.sum_equiv eo
  intro b
  rw [he, Equiv.symm_apply_apply]

/-- Composing two surjections uses only the outer labels. -/
theorem Reaches.compose [Fintype Q] (h : Reaches V J Q) (k : Reaches W Q Q') :
    Reaches (joined V W) J Q' := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  let D (j : J) (u : Q') (x : I × I') := ∑ t, A j t x.1 * B t u x.2
  refine ⟨D,fun T => ?_⟩
  choose b hb using fun y => hB (fun u y' => T u (y,y'))
  choose z hz using fun o' => hA (fun t y => b y t o')
  refine ⟨fun j o => z o.2 j o.1, ?_⟩
  rintro u ⟨y,y'⟩
  rw [← hb y u y']
  have formula (j : J) (x : I) (a : I') :
      D j u (x,a) * (∑ o, joined V W o (x,a) (y,y') * z o.2 j o.1) =
      ∑ t, ∑ p, B t u a * (W p a y' * (A j t x * ∑ o, (V o x y : ℚ) * z p j o)) := by
    unfold D
    rw [sum_mul]
    simp only [joined, Int.cast_mul, Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  conv_lhs =>
    rw [actRat]
    arg 2; ext j
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    arg 2; ext a
    rw [formula]
  simp only [actRat, ← hz, mul_sum]
  -- Put both sides in the same summation order.
  conv_lhs =>
    arg 2; ext j
    arg 2; ext x
    rw [sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]

variable {d i j m k n q : ℕ} {c : Bool}

theorem from_minor [Fintype Q] [DecidableEq Q] [DecidableEq I]
    (A : J → Q → I → ℤ) (Y : Matrix (J × O) (Q × I) ℤ)
    (h : (system V A * Y).det ≠ 0) : Reaches V J Q := by
  let D := asRat (system V A)
  have he : (D * asRat Y).det ≠ 0 := by
    change (((system V A).map (Int.castRingHom ℚ)) * Y.map (Int.castRingHom ℚ)).det ≠ 0
    rw [← Matrix.map_mul,← RingHom.mapMatrix_apply,← RingHom.map_det]
    simpa using h
  have hr : Function.Surjective D.mulVec :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨asRat Y * (D * asRat Y)⁻¹,by rw [← Matrix.mul_assoc]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he)⟩
  refine ⟨fun j u x => (A j u x : ℚ), fun T => ?_⟩
  obtain ⟨b,hb⟩ := hr (Function.uncurry T)
  refine ⟨Function.curry b,fun u x => ?_⟩
  rw [← show _ = T u x from congrFun hb (u,x)]
  simp only [actRat,D,asRat,system,Matrix.mulVec,dotProduct,of_apply,Fintype.sum_prod_type,
    Function.curry, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul,
    sum_mul,mul_sum,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem block_step (hd : 1 ≤ d) (c : Bool)
    (capacity : q*(d+2)^n ≤ m*(count d c)^n)
    (threshold : (((d+2)^n:ℕ):ℝ) ≤ q * weight c (d+2:ℕ)) :
    Reaches (words (block d c) n) (Fin m) (Fin q) := by
  obtain ⟨A,Y,h⟩ := LargePrime.compression hd c capacity threshold
  exact from_minor A Y h

theorem combine
    (a : Reaches (words V i) (Fin m) (Fin k))
    (b : Reaches (words V j) (Fin k) (Fin q)) :
    Reaches (words V (i+j)) (Fin m) (Fin q) := by
  apply Reaches.relabel (a.compose b) (Fin.appendEquiv i j) (Fin.appendEquiv i j)
  intro o x y
  simp [words,joined,Fin.prod_univ_add,Fin.appendEquiv]

theorem Reaches.pad (h : Reaches V (Fin m) Q) (hm : m ≤ k) : Reaches V (Fin k) Q := by
  obtain ⟨A,ha⟩ := h
  let e := Fin.castLEEmb hm
  refine ⟨Function.extend e A 0,fun T => ?_⟩
  obtain ⟨z,hz⟩ := ha T
  refine ⟨Function.extend e z 0,fun u x => ?_⟩
  rw [← hz, actRat, actRat]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro t ht
    simp [Function.extend_apply' _ _ _ ht]
  intro i
  rw [e.injective.extend_apply,e.injective.extend_apply]

theorem square [DecidableEq I] (h : Reaches V J I) :
    ∃ (A : J → Matrix I I ℚ) (L : J → Matrix O (I × I) ℚ),
      (∑ j, kronecker (A j) (1 : Matrix I I ℚ) * asRat (flat V) * L j) = 1 := by
  obtain ⟨A,ha⟩ := h
  choose b hb using fun a : I × I =>
    ha (fun x y => (1 : Matrix (I × I) (I × I) ℚ) (x,y) a)
  refine ⟨fun j => Matrix.of (A j), fun j => Matrix.of fun o a => b a j o,?_⟩
  ext ⟨x,y⟩ a
  rw [← hb a x y]
  simp [actRat,Matrix.sum_apply,Matrix.mul_apply,asRat,flat,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite,ite_mul,mul_sum,sum_mul,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

variable {N : ℕ}

theorem rational_sites {T : Type} [Fintype T] [DecidableEq T]
    (h : Reaches (words (block d c) N) (Fin m) (Word d N)) :
    let I := Fin N → Index d
    ∃ (A : Fin m → Matrix (T × I) (T × I) ℚ)
      (B : Matrix (T × I) (T × I) ℚ)
      (L : Fin m → Matrix (Fin N → Cell d) (I × I) ℚ),
      (∑ j, kronecker (A j) B * token T (powerMat (polar d c) N) *
        L j) = token T (1 : Matrix (I × I) (I × I) ℚ) := by
  intro I
  obtain ⟨A,L,h1⟩ := square h
  obtain ⟨W,M,hw⟩ := word_extract d N c
  have eq :
      (∑ j, kronecker (A j * asRat W) (asRat W) * powerMat (polar d c) N *
        (asRat M * L j)) = (1 : Matrix (I × I) (I × I) ℚ) := by
    rw [← h1,hw]
    apply Finset.sum_congr rfl
    intro j _
    have hk : kronecker (A j * asRat W) (asRat W) =
        kronecker (A j) (1 : Matrix I I ℚ) * kronecker (asRat W) (asRat W) := by
      simpa only [kronecker,Matrix.one_mul] using
        Matrix.mul_kronecker_mul (A j) (asRat W) (1 : Matrix I I ℚ) (asRat W)
    rw [hk]
    simp only [Matrix.mul_assoc]
  refine ⟨fun j => kronecker (1 : Matrix T T ℚ) (A j * asRat W),
    kronecker (1 : Matrix T T ℚ) (asRat W),fun j => asRat M * L j,?_⟩
  have eT := congrArg (token T) eq
  rw [tok_sum] at eT
  rw [← eT]
  apply Finset.sum_congr rfl
  intro j _
  rw [tok_out,tok_in]

end IntegralSlices.RationalBlocks

namespace PLDR.Wires.ScalarExtension
open Matrix Finset Slices IntegralSlices.RationalBlocks IntegralSlices.RestrictedImage
open scoped Kronecker

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    {d N m : ℕ} {c : Bool}

theorem rational_transfer (e : I ≃ IntegralSlices.Index d)
    (h : Reaches (IntegralSlices.words (IntegralSlices.block d c) N) (Fin m) (Word d N)) :
    possible S (power (blockSlices (polar (if c then centering I else 1))) N) m := by
  let a := Equiv.arrowCongr (Equiv.refl (Fin N)) e
  let b : ((Fin N → I) × (Fin N → I)) ≃ (Fin N → IntegralSlices.Cell d) :=
    (a.prodCongr a).trans (Equiv.arrowProdEquivProdArrow (Fin N)
      (fun _ => IntegralSlices.Index d) (fun _ => IntegralSlices.Index d)).symm
  let Y := power (blockSlices (polar (if c then centering I else 1))) N
  have he (x y i j : Fin N → I) :
      (IntegralSlices.powerMat (IntegralSlices.polar d c) N (a x,a y) (b (i,j)) : ℝ) =
        Y (x,y) (i,j) := by
    simp only [Y,IntegralSlices.powerMat,power,of_apply,Rat.cast_prod]
    exact prod_congr rfl fun k _ => single_entry e c (x k) (y k) (i k) (j k)
  obtain ⟨A,B,L,h⟩ := rational_sites (T:=S) h
  obtain ⟨F,G,R,hR⟩ := reindex_equation _ Y a b he A B L h
  refine ⟨Matrix.of fun u v => F v.2.1 u (v.1,v.2.2),G,
    (Matrix.of fun p q => R p.1 p.2 q)ᵀ,?_⟩
  rw [Matrix.transpose_transpose]
  exact (pack Y F G R).trans hR

/-- The intermediate row count k is not an additional external label. -/
theorem two_blocks (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d i j k : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (cap1 : k*(d+2)^i ≤ IntegralSlices.ceiling d c (i+j)*(IntegralSlices.count d c)^i)
    (test1 : (((d+2)^i:ℕ):ℝ) ≤ k * weight c (d+2:ℕ))
    (cap2 : (d+2)^(i+j)*(d+2)^j ≤ k*(IntegralSlices.count d c)^j)
    (test2 : (((d+2)^j:ℕ):ℝ) ≤ (((d+2)^(i+j):ℕ):ℝ) * weight c (d+2:ℕ)) :
    minimumLabels S (source K c (i+j)) = IntegralSlices.ceiling d c (i+j) ∧
    ∀ m, possible S (source K c (i+j)) m ↔ IntegralSlices.ceiling d c (i+j) ≤ m := by
  have a := combine (block_step hd c cap1 test1) (block_step hd c cap2 test2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Word d (i+j)) (β:=Fin ((d+2)^(i+j))) (by simp [Word,IntegralSlices.Index])
  have b := a.rows e
  have v (m : ℕ) (h : IntegralSlices.ceiling d c (i+j) ≤ m) :
      possible S (source K c (i+j)) m :=
    rational_transfer (Fintype.equivOfCardEq (by rw [hw,Fintype.card_fin])) (b.pad h)
  let E := {m | possible S (source K c (i+j)) m}
  have r : IntegralSlices.ceiling d c (i+j) ∈ E := v _ le_rfl
  exact ⟨le_antisymm (Nat.sInf_le r) (lower hd hw (Nat.sInf_mem (s:=E) ⟨_,r⟩)),
    fun m => ⟨lower hd hw, v m⟩⟩

end PLDR.Wires.ScalarExtension

namespace IntegralSlices

/-- Arithmetic hypotheses for the two rectangular blocks.
Here d+2 is the feature width and k counts internal rows. -/
def blockFit (d : ℕ) (c : Bool) (i j k : ℕ) : Prop :=
  let w := d+2
  let a := w * (w - 2*(if c then 1 else 0))
  let r := count d c
  k*w^i ≤ ceiling d c (i+j)*r^i ∧ w^i*(2*r) ≤ k*a ∧
    w^(i+j)*w^j ≤ k*r^j ∧ w^j*(2*r) ≤ w^(i+j)*a

instance (d : ℕ) (c : Bool) (i j k : ℕ) : Decidable (blockFit d c i j k) := by
  unfold blockFit
  dsimp
  infer_instance

def blockRange (d : ℕ) (c : Bool) (N : ℕ) : Prop :=
  ∃ i j k, N = i+j ∧ blockFit d c i j k

private theorem convert_test {d n q : ℕ} (hd : 1 ≤ d) (c : Bool)
    (h : (d+2)^n * (2*count d c) ≤ q*((d+2)*((d+2)-2*(if c then 1 else 0)))) :
    (((d+2)^n:ℕ):ℝ) ≤ q * RestrictedImage.weight c (d+2:ℕ) := by
  have hn : 2*(if c then 1 else 0) ≤ d+2 := by split <;> omega
  have eq : (((d+2:ℕ):ℝ)*(((d+2:ℕ):ℝ)+1)-2*(if c then 1 else 0)) = 2*(count d c:ℝ) := by
    have ht := count_twice d c
    cases c <;> simp at ht ⊢ <;>
      have a := congrArg Nat.cast (α:=ℕ) (β:=ℝ) ht <;> push_cast at a <;> linarith
  have pos : 0 < (count d c : ℝ) := by exact_mod_cast positive d c
  rw [RestrictedImage.weight,eq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have g := (Nat.cast_le (α:=ℝ)).mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn] at g
  simpa only [Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero] using g

end IntegralSlices

namespace PLDR.Wires.ScalarExtension
open Matrix Slices
open IntegralSlices (blockRange blockFit ceiling exactRange)

theorem by_blocks (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    {K : Type} [Fintype K] [DecidableEq K] (d N : ℕ) (c : Bool)
    (hd : 1 ≤ d) (hw : Fintype.card (Option K) = d+2)
    (h : exactRange d c N ∨ blockRange d c N) :
    minimumLabels S (source K c N) = ceiling d c N ∧
    ∀ m, possible S (source K c N) m ↔ ceiling d c N ≤ m := by
  rcases h with hr | ⟨i,j,k,rfl,hb⟩
  · exact ⟨(exact_min S hd hw hr 0).1,fun m => (exact_min S hd hw hr m).2⟩
  exact two_blocks S d i j k c hd hw hb.1 (IntegralSlices.convert_test hd c hb.2.1)
    hb.2.2.1 (IntegralSlices.convert_test hd c hb.2.2.2)

end PLDR.Wires.ScalarExtension

namespace IntegralSlices

private def splitWorks (d : ℕ) (c : Bool) (N i : ℕ) : Bool :=
  let k := ceiling d c N * count d c ^ i / (d+2)^i
  decide (i ≤ N ∧ blockFit d c i (N-i) k)

private def checkSplit (d : ℕ) (c : Bool) (N : ℕ) : Bool :=
  splitWorks d c N (N/2) || splitWorks d c N (N/2+1) || splitWorks d c N (N/2+2)

private theorem split_range {d N : ℕ} {c : Bool} (h : checkSplit d c N = true) :
    blockRange d c N := by
  have ok (i : ℕ) (hi : splitWorks d c N i = true) : blockRange d c N := by
    unfold splitWorks at hi
    obtain ⟨hle,he⟩ := of_decide_eq_true hi
    exact ⟨i,N-i,_,by omega,he⟩
  simp only [checkSplit,Bool.or_eq_true] at h
  rcases h with (h|h)|h <;> exact ok _ h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem span64 : ((List.range 254).all fun i =>
    checkSplit 62 false (i+3) && checkSplit 62 true (i+3)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem span3 : ((List.range 250).all fun i =>
    checkSplit 1 true (i+7)) = true := by
  decide +kernel

theorem at64 (N : ℕ) (c : Bool) (hn : N ≤ 256) : exactRange 62 c N ∨ blockRange 62 c N := by
  by_cases a : N ≤ 3
  · exact .inl (.inl a)
  have e := List.all_eq_true.mp span64 (N-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega)] at e
  simp only [Bool.and_eq_true] at e
  cases c
  · exact .inr (split_range e.1)
  · exact .inr (split_range e.2)

theorem at3 (N : ℕ) (c : Bool) (hn : N ≤ 256) : exactRange 1 c N ∨ blockRange 1 c N := by
  cases c
  · exact .inl (.inr (.inr (.inr (.inl ⟨rfl,by decide⟩))))
  by_cases a : N ≤ 11
  · exact .inl (.inr (.inr (.inr (.inr ⟨rfl,.inr ⟨rfl,.inl a⟩⟩))))
  have e := List.all_eq_true.mp span3 (N-7) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega)] at e
  exact .inr (split_range e)

private def testPair (d N : ℕ) (c : Bool) : Bool :=
  (N == 4 && (d == 2 && c)) ||
    (d == 1 && c && decide (N ≤ 11)) || (d == 2 && c && N == 5) ||
    checkSplit d c N

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 4096 in
private theorem spanGrid : ((List.range 62).all fun a =>
    (List.range 117).all fun b =>
      testPair (a+1) (b+4) false && testPair (a+1) (b+4) true) = true := by
  decide +kernel

theorem grid {d N : ℕ} (c : Bool) (hd : 1 ≤ d) (hw : d+2 ≤ 64) (hn : N ≤ 120)
    (exc : N = 4 → ¬ (d+2 = 4 ∧ c = true)) :
    exactRange d c N ∨ blockRange d c N := by
  by_cases a : N ≤ 3
  · exact .inl (.inl a)
  have e := List.all_eq_true.mp (List.all_eq_true.mp spanGrid (d-1)
    (List.mem_range.mpr (by omega))) (N-4) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hd,Nat.sub_add_cancel (show 4 ≤ N by omega)] at e
  simp only [Bool.and_eq_true] at e
  have h : testPair d N c = true := by cases c; exact e.1; exact e.2
  simp only [testPair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with (((⟨hn4,h,rfl⟩ | ⟨⟨rfl,rfl⟩,he⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | h)
  · exact (exc hn4 ⟨by omega,rfl⟩).elim
  · exact at3 _ _ (by omega)
  · left
    exact .inr (.inr (.inr (.inr ⟨rfl,.inl (by unfold transferFits; decide +kernel)⟩)))
  exact .inr (split_range h)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4096 in
private theorem otherWidths :
    ((List.range 4).all fun b => let n := b+5
      (List.range (n*2^n-64)).all fun a =>
        checkSplit (a+63) false n && checkSplit (a+63) true n) = true := by
  decide +kernel

theorem small_power {d N : ℕ} (c : Bool) (hd : 1 ≤ d) (hn : N ≤ 8)
    (exc : N = 4 → ¬ (d+2 = 4 ∧ c = true)) :
    exactRange d c N ∨ blockRange d c N := by
  by_cases hw : d+2 ≤ 64
  · exact grid c hd hw (by omega) exc
  by_cases hl : N*2^N ≤ d+2
  · exact .inl (.inr (.inl (wide d N c hl)))
  have h5 : 5 ≤ N := by
    by_contra! e
    have : N*2^N ≤ 4*2^4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have e := List.all_eq_true.mp otherWidths (N-5) (List.mem_range.mpr (by omega))
  dsimp only at e
  rw [Nat.sub_add_cancel h5] at e
  have g := List.all_eq_true.mp e (d-63) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega)] at g
  simp only [Bool.and_eq_true] at g
  cases c
  · exact .inr (split_range g.1)
  · exact .inr (split_range g.2)

end IntegralSlices
