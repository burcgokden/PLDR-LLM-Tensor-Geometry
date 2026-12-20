module
public import Proofs.Multiply

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}
variable [Field K] [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype L] [Fintype T]

omit [Fintype A] [Fintype C] in
lemma gamma_change_aux [Nonempty B] [Nonempty D] (F : Tensor K A B L) (G : Tensor K C D J)
    (u : A ≃ C) (v : B ≃ D) (w : L ≃ J)
    (e : ∀ a l b, F a l b = G (u a) (w l) (v b)) : gamma F ≤ gamma G := by
  obtain ⟨r,X,hx,ex⟩ := gamma_matrix G
  let Y := X.submatrix v (Equiv.refl _)
  have he : probe F Y = (probe G X).submatrix w (u.prodCongr (Equiv.refl _)) := by
    ext i j
    apply Fintype.sum_equiv v
    intro b
    simp [e,Y]
  have h := probe_bound F Y
  rw [he,rank_submatrix,rank_submatrix] at h
  rw [ex]
  exact (le_div_iff₀ (by positivity)).mpr h

omit [Fintype A] [Fintype C] in
lemma gamma_change [Nonempty B] [Nonempty D] (F : Tensor K A B L) (G : Tensor K C D J)
    (u : A ≃ C) (v : B ≃ D) (w : L ≃ J)
    (e : ∀ a l b, F a l b = G (u a) (w l) (v b)) : gamma F = gamma G := by
  refine le_antisymm (gamma_change_aux F G u v w e)
    (gamma_change_aux G F u.symm v.symm w.symm ?_)
  intro a l b
  simp [e]

def dotTensor (K I : Type) [Field K] : Tensor K I I Unit :=
  fun i => Matrix.of fun _ j => if i=j then 1 else 0

lemma gamma_dot [Nonempty I] : gamma (dotTensor K I) = 1/(Fintype.card I:ℝ) := by
  apply le_antisymm
  · refine (gamma_le _ ⊤ (by simp [Fintype.card_pos])).trans ?_
    have h := (outputs (dotTensor K I) ⊤).finrank_le
    rw [finrank_pi,Fintype.card_unit] at h
    rw [finrank_top,finrank_pi]
    gcongr
    exact_mod_cast h
  · obtain ⟨_,X,hx,ex⟩ := gamma_matrix (dotTensor K I)
    have h : 0 < (probe (dotTensor K I) X).rank := by
      apply rank_pos
      intro e
      have hX : X = 0 := by
        ext i j
        simpa [probe,dotTensor,Matrix.mul_apply,ite_mul] using congrArg
          (fun M => M () (i,j)) e
      rw [hX,rank_zero] at hx
      omega
    rw [ex]
    have he : (1:ℝ) ≤ (probe (dotTensor K I) X).rank := by exact_mod_cast h
    gcongr
    exact rank_le_card_height _

lemma gamma_outer [Nonempty I] : gamma (outer (K:=K) I) = Fintype.card I := by
  obtain ⟨_,X,hx,ex⟩ := gamma_matrix (outer (K:=K) I)
  have h : probe (outer (K:=K) I) X = (1 : Matrix I I K) ⊗ₖ X := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [probe,outer,Matrix.mul_apply,Matrix.one_apply,ite_and,ite_mul]
  rw [ex,h,rank_tensor,rank_one,Nat.cast_mul]
  field_simp

lemma gamma_tokens [Nonempty B] [Nonempty T] (F : Tensor K A B L) :
    gamma (tokens F T) = 1/(Fintype.card T:ℝ) * gamma F := by
  rw [← gamma_dot (K:=K),← gamma_tensor]
  apply gamma_change _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.uniqueProd _ _).symm
  rintro ⟨t,a⟩ i ⟨s,b⟩
  by_cases h : t=s <;> simp [tokens,tensor,dotTensor,h]

theorem gamma_power [Nonempty B] (F : Tensor K A B L) (n : ℕ) :
    gamma (power F n) = gamma F ^ n := by
  induction n with
  | zero =>
    have h : gamma (power F 0) = gamma (dotTensor K Unit) := by
      apply gamma_change _ _ (Equiv.ofUnique _ _) (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)
      intros
      simp [power,dotTensor]
    rw [h,gamma_dot];simp
  | succ n ih =>
    rw [pow_succ',← ih,← gamma_tensor]
    symm
    apply gamma_change _ _ (Fin.consEquiv fun _ => A) (Fin.consEquiv fun _ => B)
      (Fin.consEquiv fun _ => L)
    intro i j k
    simp [power,tensor,Fin.prod_univ_succ,Fin.consEquiv]

lemma gamma_cap [Nonempty B] (F : Tensor K A B L) : gamma F ≤ Fintype.card A := by
  have h := probe_bound F (1 : Matrix B B K)
  rw [rank_one] at h
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card B:ℝ) by positivity)
  apply h.trans
  rw [← Nat.cast_mul,← Fintype.card_prod]
  exact Nat.cast_le.mpr (rank_le_card_width _)

end BilinearRates
