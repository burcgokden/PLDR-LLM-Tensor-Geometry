module
public import SliceCore.EightFourth
public import SliceCore.Regions

/-! Composition of integral rectangles and finite arithmetic ranges. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Incidence

def blockFit (d : ℕ) (c : Bool) (i j k : ℕ) : Prop :=
  let w := d+2
  let a := w * (w - 2*(if c then 1 else 0))
  let r := count d c
  (k+4)*w^i ≤ ceiling d c (i+j)*r^i ∧ w^i*(2*r) ≤ k*a ∧
    (w^(i+j)+4)*w^j ≤ k*r^j ∧ w^j*(2*r) ≤ w^(i+j)*a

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

theorem of_blocks {d N : ℕ} {c : Bool} (hd : 1 ≤ d) (h : blockRange d c N) :
    Realizes d c N (ceiling d c N) := by
  obtain ⟨i,j,k,rfl,a,b,f,g⟩ := h
  exact (combine (rectangular_integer hd c a (convert_test hd c b))
    (rectangular_integer hd c f (convert_test hd c g))).realize le_rfl

private def splitWorks (d : ℕ) (c : Bool) (N i : ℕ) : Bool :=
  let k := ceiling d c N * count d c ^ i / (d+2)^i - 4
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


private def check (d N : ℕ) (c : Bool) : Bool :=
  (c == false && (d+2)%2 == 1) || (d == 1 && c && decide (N ≤ 11)) ||
    (d == 2 && c && (N == 4 || N == 5)) || (d == 6 && c == false && N == 4) ||
    ceiling d c N == 2^N || checkSplit d c N

private theorem checked {d N : ℕ} {c : Bool} (hd : 1 ≤ d) (h : check d N c = true)
    (he : ¬ (d=2 ∧ c=true ∧ N=4)) :
    Realizes d c N (ceiling d c N) := by
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ((((⟨rfl,h⟩|⟨⟨rfl,rfl⟩,h⟩)|⟨⟨rfl,rfl⟩,h|rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩)|h)|h
  · exact covered_exact hd (.inr (.inr (.inr (.inl ⟨rfl,h⟩))))
  · exact covered_exact hd (.inr (.inr (.inr (.inr ⟨rfl,.inr ⟨rfl,.inl h⟩⟩))))
  · exact (he ⟨rfl,rfl,h⟩).elim
  · exact covered_exact hd (.inr (.inr (.inr (.inr ⟨rfl,.inl (by unfold transferFits; decide +kernel)⟩))))
  · exact eight_four
  · exact covered_exact hd (.inr (.inl h))
  exact of_blocks hd (split_range h)

private def test (d N : ℕ) : Bool := check d N false && check d N true

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 4096 in
private theorem grid : ((List.range 62).all fun a =>
    (List.range 253).all fun b => test (a+1) (b+4)) = true := by
  decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 4096 in
private theorem large : ((List.range 8).all fun i => let N := i+4
    ((List.range ((N*2^N)/256+1)).all fun j =>
      (List.range 256).all fun a => test (j*256+a+63) N)) = true := by
  decide +kernel

def window (d N : ℕ) := (d+2 ≤ 64 ∧ N ≤ 256) ∨ N ≤ 11

theorem in_window {d N : ℕ} {c : Bool} (hd : 1 ≤ d) (hw : window d N)
    (he : ¬ (d=2 ∧ c=true ∧ N=4)) :
    Realizes d c N (ceiling d c N) := by
  by_cases hn : N ≤ 3
  · exact covered_exact hd (.inl hn)
  by_cases h : N*2^N ≤ d+2
  · exact covered_exact hd (.inr (.inl (wide d N c h)))
  have ht : test d N = true := by
    unfold window at hw
    by_cases hb : d+2 ≤ 64
    · have g := List.all_eq_true.mp (List.all_eq_true.mp grid (d-1)
        (List.mem_range.mpr (by omega))) (N-4) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hd,Nat.sub_add_cancel (show 4 ≤ N by omega)] at g
      exact g
    have e := List.all_eq_true.mp large (N-4) (List.mem_range.mpr (by omega))
    dsimp only at e
    rw [Nat.sub_add_cancel (show 4 ≤ N by omega)] at e
    have g := List.all_eq_true.mp e ((d-63)/256) (List.mem_range.mpr (by omega))
    have f := List.all_eq_true.mp g ((d-63)%256) (List.mem_range.mpr (by omega))
    rw [show (d-63)/256*256+(d-63)%256+63=d by omega] at f
    exact f
  apply checked hd _ he
  cases c
  · exact (Bool.and_eq_true _ _ |>.mp ht).1
  · exact (Bool.and_eq_true _ _ |>.mp ht).2

end IntegralSlices.Incidence
