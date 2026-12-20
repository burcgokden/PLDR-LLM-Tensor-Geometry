module
public import Proofs.CutPrice

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open Real
open scoped Classical

def rotate (F : Tri A B C) : Tri B C A := fun j k i => F i j k

def exchange {X Y : Type} (p : A × X × Y) := (p.1,p.2.2,p.2.1)

lemma rotated_wires (P : Price (1/2) (1/2) (1/2))
    [Fintype A] [Fintype B] [Fintype C] (F : Tri A B C) (X Y Z : Type)
    [Fintype X] [Fintype Y] [Fintype Z] :
    P.H (rotate (wires F X Y Z)) = P.H (wires (rotate F) Y Z X) := by
  apply le_antisymm
  · refine le_trans (le_of_eq ?_) (P.select _ exchange exchange id)
    congr 1;funext i j k
    simp [rotate,wires,exchange,and_comm,and_assoc,eq_comm]
  · refine le_trans (le_of_eq ?_) (P.select _ exchange exchange id)
    congr 1;funext i j k
    simp [rotate,wires,exchange,and_comm,and_assoc,eq_comm]

/-- Relabel the price along with the sites. No invariance under
permutation is required of a fixed price system. -/
def rotated (P : Price (1/2) (1/2) (1/2)) : Price (1/2) (1/2) (1/2) where
  H := fun F => P.H (rotate F)
  positive := P.positive
  power_law := by intro _ _ _ _ _ _ F n;exact P.power_law (rotate F) n
  select := by
    intro I J L U V W _ _ _ _ _ _ F p q r
    exact P.select (rotate F) q r p
  diagonal := by
    intro I _ _ F h
    apply P.diagonal
    intro i j k
    rw [rotate,h]
    grind
  attach := by
    intro I J L _ _ _ F h X Y Z _ _ _ _ _ _
    obtain ⟨i,j,k,h⟩ := h
    rw [rotated_wires,P.attach _ ⟨j,k,i,h⟩];ring
  local_maps := by
    intro I J L U V W _ _ _ _ _ _ F A B C
    refine le_trans (le_of_eq ?_) (P.local_maps (rotate F) B Cᵀ Aᵀ)
    congr 1;funext v w u
    simp only [rotate,transpose_apply,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma cut_pos [Fintype A] [Fintype B] [Fintype C]
    {F : Tri A B C} (h : ∃ i j k, F i j k ≠ 0) : 0 < (cut F).rank := by
  obtain ⟨i,j,k,h⟩ := h
  by_contra! hz
  have hb := Submodule.finrank_eq_zero.mp
    (show Module.finrank ℝ (Submodule.span ℝ (Set.range (cut F).col)) = 0 from
      Nat.eq_zero_of_le_zero hz)
  have he : (cut F).col (j,k) ∈ Submodule.span ℝ (Set.range (cut F).col) :=
    Submodule.subset_span ⟨_,rfl⟩
  rw [hb,Submodule.mem_bot] at he
  exact h (congrFun he i)

theorem flattening_price [Fintype A] [Fintype B] [Fintype C]
    (P : Price (1/2) (1/2) (1/2)) (F : Tri A B C) (h : ∃ i j k, F i j k ≠ 0) :
    bits (cut F).rank ≤ P.H F / log 2 ∧
    bits (cut (rotate F)).rank ≤ P.H F / log 2 ∧
    bits (cut (rotate (rotate F))).rank ≤ P.H F / log 2 := by
  obtain ⟨i,j,k,h⟩ := h
  have h1 := row_price P F (cut_pos ⟨i,j,k,h⟩)
  have h2 := row_price (rotated (rotated P)) (rotate F) (cut_pos ⟨j,k,i,h⟩)
  have h3 := row_price (rotated P) (rotate (rotate F)) (cut_pos ⟨k,i,j,h⟩)
  have h0 := (log_pos (show (1:ℝ)<2 by norm_num)).le
  exact ⟨div_le_div_of_nonneg_right h1 h0,div_le_div_of_nonneg_right h2 h0,
    div_le_div_of_nonneg_right h3 h0⟩

end PLGAPrice
