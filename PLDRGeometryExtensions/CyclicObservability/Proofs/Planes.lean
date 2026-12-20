module

public import Proofs.Window
public import Proofs.Regular
public import Proofs.ReuseSchedule

/-! The same adjacent-plane convention for the bias witness and the
key and query matrices of all three panels. The feature equivalence
also handles cyclic and anchored coordinates. -/
@[expose] public section
noncomputable section
namespace PLDR.Visible.Rotary
open Matrix Wires Metric.Reuse Finset
variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def planes (e : I ≃ Fin d) (freq : ℕ → ℝ) (n : ℕ) : Mat I :=
  Matrix.of fun i j => turn freq n (Pi.single (e j) 1) (e i)

theorem planes_apply (e : I ≃ Fin d) (freq : ℕ → ℝ) (n : ℕ) (v : I → ℝ) (i : I) :
    (planes e freq n *ᵥ v) i = turn freq n (v ∘ e.symm) (e i) := by
  have sum (k : Fin d) : ∑ j, ((Pi.single (e j) 1 : Fin d → ℝ) k) * v j = v (e.symm k) := by
    simp [Pi.single_apply,← e.symm_apply_eq,ite_mul]
  simp only [planes,mulVec,dotProduct,Matrix.of_apply,turn]
  split
  · split <;> simp only [sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum,
      sum,Function.comp_apply]
  · exact sum _

theorem turn_add (freq : ℕ → ℝ) (n m : ℕ) (v : Fin d → ℝ) :
    turn freq (n+m) v = turn freq m (turn freq n v) := by
  funext j
  by_cases h : j.val/2*2+1 < d
  · have e : (j.val/2*2+1)/2 = j.val/2 := by omega
    by_cases k : j.val%2 = 0
    all_goals
      simp [turn,h,k,e,add_mul,Real.cos_add,Real.sin_add]
      ring
  · simp [turn,h]

theorem planes_add (e : I ≃ Fin d) (freq : ℕ → ℝ) (n m : ℕ) :
    planes e freq (n+m) = planes e freq m * planes e freq n := by
  ext i j
  change turn freq (n+m) (Pi.single (e j) 1) (e i) =
    (planes e freq m *ᵥ fun k => planes e freq n k j) i
  rw [turn_add,planes_apply]
  simp [planes,Function.comp_def]

theorem skew (freq : ℕ → ℝ) (n : ℕ) (i j : Fin d) :
    turn freq n (Pi.single j 1) i = turn (fun k => -freq k) n (Pi.single i 1) j := by
  by_cases same : i.val/2 = j.val/2
  · by_cases h : j.val/2*2+1 < d
    · have u : (⟨j.val/2*2,by omega⟩ : Fin d) = i ↔ i.val%2 = 0 := by rw [Fin.ext_iff]; dsimp; omega
      have v : (⟨j.val/2*2+1,h⟩ : Fin d) = i ↔ i.val%2 ≠ 0 := by rw [Fin.ext_iff]; dsimp; omega
      have a : (⟨j.val/2*2,by omega⟩ : Fin d) = j ↔ j.val%2 = 0 := by rw [Fin.ext_iff]; dsimp; omega
      have b : (⟨j.val/2*2+1,h⟩ : Fin d) = j ↔ j.val%2 ≠ 0 := by rw [Fin.ext_iff]; dsimp; omega
      by_cases hi : i.val%2 = 0 <;> by_cases hj : j.val%2 = 0 <;>
        simp [turn,same,Pi.single_apply,h,u,v,a,b,hi,hj]
    · have : i = j := Fin.ext (by omega)
      subst i
      simp [turn,h]
  have ne : i ≠ j := fun h => same (by rw [h])
  simp only [turn,Pi.single_apply,Fin.ext_iff]
  split_ifs <;> first | omega | simp_all only [mul_zero,zero_add,sub_zero]

theorem inverse_turn (freq : ℕ → ℝ) (n : ℕ) (v : Fin d → ℝ) :
    turn freq n (turn (fun k => -freq k) n v) = v := by
  funext j
  by_cases h : j.val/2*2+1 < d
  · have e : (j.val/2*2+1)/2 = j.val/2 := by omega
    by_cases k : j.val%2 = 0
    · have hj : (⟨j.val/2*2,by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      simp [turn,h,k,e,hj]
      linear_combination v j * Real.sin_sq_add_cos_sq ((n:ℝ) * freq (j.val/2))
    · have hj : (⟨j.val/2*2+1,h⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      simp [turn,h,k,e,hj]
      linear_combination v j * Real.sin_sq_add_cos_sq ((n:ℝ) * freq (j.val/2))
  · simp [turn,h]

theorem planes_orthogonal (e : I ≃ Fin d) (freq : ℕ → ℝ) (n : ℕ) :
    planes e freq n * (planes e freq n)ᵀ = 1 := by
  have h : (planes e freq n)ᵀ = planes e (fun j => -freq j) n := by
    ext i j
    exact skew freq n (e j) (e i)
  rw [h]
  ext i j
  change (planes e freq n *ᵥ fun k => planes e (fun j => -freq j) n k j) i = _
  rw [planes_apply]
  simp [planes,Function.comp_def,inverse_turn,Pi.single_apply,Matrix.one_apply]

theorem planes_rotations (e : I ≃ Fin d) (freq : ℕ → ℝ) (q : ℕ) (hq : q ≤ d)
    (h : ∀ k, 1 ≤ k → k ≤ d → ∀ z : Fin d → ℝ, turn freq k z = -z → z = 0) :
    rotations q (planes e freq) := by
  refine ⟨planes_orthogonal e freq,planes_add e freq,?_⟩
  intro k hk hu v hv
  have t := congrArg (fun u => planes e freq k *ᵥ u) hv
  simp only [Matrix.mulVec_mulVec,planes_orthogonal,one_mulVec,mulVec_neg] at t
  have hz : turn freq k (v ∘ e.symm) = -(v ∘ e.symm) := by
    funext i
    have a := congrFun t (e.symm i)
    simpa [planes_apply] using (congrArg Neg.neg a).symm
  have zero := h k hk (hu.trans hq) _ hz
  funext i
  simpa using congrFun zero (e i)

end PLDR.Visible.Rotary

namespace PLDR.Metric.Network
open Matrix Visible Reuse
open scoped Matrix.Norms.Elementwise ContDiff

theorem all_network_frames {d M : ℕ} {I C T O H Θ : Type}
    [Fintype I] [DecidableEq I] [Fintype H] [Fintype C]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (e : I ≃ Fin d) (freq : ℕ → ℝ) (hd : Function.Injective (Rotary.nodes (d:=d) freq))
    (p : Floors) (hp : p.valid) (r : Network.Panel I O C T)
    (W : Θ → Weights I O H M) (F : Θ → Branches I C T H M)
    (hw : free p W) (h : Regular W F)
    (a : C → ℕ) (pos : ∀ j, Fin (a j) → T)
    (hr : ∀ j i, r.rot j (pos j i) = Rotary.planes e freq i.val) :
    let Q (θ : Θ) (j : C) : Matrix (Fin (a j)) (Fin d) ℝ :=
      Matrix.of fun i k => Network.query p (W θ) (F θ) r j (pos j i) (e.symm k)
    ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, ∀ j, (Q θ j).rank = min (a j) d ∧
      ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by
  classical
  intro Q
  obtain ⟨z,hz⟩ := hw (fun _ _ => false) 0 0 0 0 (Rotary.biasVector d ∘ e) 0
  have one (j : C) : ∃ S : Set Θ, IsOpen S ∧ Dense S ∧ ∀ θ ∈ S,
      (Q θ j).rank = min (a j) d ∧
      ∀ ν : ℕ, 1 ≤ ν → (Rotary.HasFrame (Q θ j) ν ↔ d + ν ≤ a j) := by
    have ha (i : Fin (a j)) (k : Fin d) (θ : Θ) :
        AnalyticAt ℝ (fun t => Q t j i k) θ :=
      (smooth_query p r hp h (x:=θ) (t:=id) contDiffAt_id j (pos j i) (e.symm k)).analyticAt
    have eq : Q z j = Rotary.rotatedBias (a j) d freq := by
      ext i k
      simp [Q,Network.query,hz,setting,hr,Rotary.planes_apply,Function.comp_def,Rotary.rotated_input]
    obtain ⟨S,ho,hg,hs⟩ := Rotary.windows freq hd (fun θ => Q θ j) ha z eq
    refine ⟨S,ho,hg,fun θ hθ => ⟨(hs θ hθ).1,fun ν hν => ⟨?_,?_⟩⟩⟩
    · rintro ⟨U,hU,hu⟩
      exact (hs θ hθ).2 ν hν U hU hu
    · intro hlen
      obtain ⟨U,hU,hu,_⟩ := PLDR.Visible.frame _ _ _ hlen (Q θ j)
      exact ⟨U,hU,hu⟩
  choose S ho hg hs using one
  have good (s : Finset C) : ∃ G : Set Θ, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, ∀ j ∈ s, θ ∈ S j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Set.univ,isOpen_univ,dense_univ,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨G,h₁,h₂,h₃⟩ := ih
      refine ⟨S j ∩ G,(ho j).inter h₁,(hg j).inter_of_isOpen_left h₂ (ho j),?_⟩
      rintro θ ⟨hj,hθ⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hj
      exact h₃ _ hθ _ hi
  obtain ⟨G,h₁,h₂,h₃⟩ := good Finset.univ
  exact ⟨G,h₁,h₂,fun θ hθ j => hs j θ (h₃ _ hθ _ (Finset.mem_univ _))⟩

end PLDR.Metric.Network
