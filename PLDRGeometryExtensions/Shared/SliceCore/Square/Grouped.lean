module
public import SliceCore.Square.Change
public import SliceCore.Square.RankGrid

/-! Six samples over the ground field give an injective grid of
side at least 64 in the scalar extension. Grouping samples can only
decrease the rank of their joint image. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Change
open Finset Module Submodule RestrictedImage Joint Rectangular Bounds
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {d n q : ℕ} (c : Bool) (Z : Test K d n q)

def six (u : Fin 6 → L) (v : Fin 6 → K) := ∑ i, u i * algebraMap K L (v i)

theorem six_injective [Infinite L] [Finite K] :
    ∃ u : Fin 6 → L, Function.Injective (six (K:=K) u) := by
  have h : Cardinal.aleph0 ≤ Module.rank K L := by
    by_contra! h
    have := Module.rank_lt_aleph0_iff.mp h
    have := Module.finite_of_finite K (M:=L)
    exact not_finite L
  obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_rank
    (n:=6) (Cardinal.natCast_lt_aleph0.le.trans h)
  refine ⟨u,?_⟩
  intro x y e
  have eq : ∑ i, (x i - y i) • u i = 0 := by
    simp only [Algebra.smul_def,map_sub,sub_mul,sum_sub_distrib]
    refine sub_eq_zero.mpr ?_
    simpa only [six,mul_comm] using e
  exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu _ eq i)

abbrev Rounds (d n : ℕ) (c : Bool) := Fin (samples d n c)
abbrev Keys := Rounds d n c × Fin (finrank K (Kernel c Z))
abbrev Input := Keys c Z → Fin 6 → K
abbrev Data := Batch d n c → Kernel c Z

def rearrange : Input c Z ≃ Data c Z where
  toFun y i := coords (Kernel c Z) (fun j => y (i.1,j) i.2)
  invFun a i k := (coords (Kernel c Z)).symm (a (i.1,k)) i.2
  left_inv y := by funext i k; simp
  right_inv a := by funext i; simp

variable (L)
def assemble : (Keys c Z → L) →ₗ[L] (Rounds d n c → Kernel c (lift L Z)) where
  toFun y i := extendCoords L c Z (fun j => y (i,j))
  map_add' a b := by
    funext i
    exact map_add (extendCoords L c Z) (fun j => a (i,j)) (fun j => b (i,j))
  map_smul' r a := by
    funext i
    exact map_smul (extendCoords L c Z) r (fun j => a (i,j))

theorem assemble_surjective : Function.Surjective (assemble L c Z) := by
  intro a
  choose x hx using fun i => extend_surjective L c Z (a i)
  exact ⟨Function.uncurry x,funext hx⟩

variable {L}

theorem assembled (u : Fin 6 → L) (y : Input c Z) (i : Rounds d n c) :
    assemble L c Z (six u ∘ y) i =
      ∑ j, u j • elem L c Z (rearrange c Z y (i,j)) := by
  let x (j : Fin 6) := fun k : Fin (finrank K (Kernel c Z)) => y (i,k) j
  have eq : (fun k => six u (y (i,k))) = ∑ j, u j • up L (x j) := by
    funext k
    simp [six,x,up]
  change extendCoords L c Z (fun k => six u (y (i,k))) = _
  rw [eq,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,extend_up]
  rfl

theorem assembled_rank (u : Fin 6 → L) (y : Input c Z) :
    dimAt c (lift L Z) (assemble L c Z (six u ∘ y)) univ ≤
      dimAt c Z (rearrange c Z y) univ := by
  let U := spanAt c Z (rearrange c Z y) univ
  change _ ≤ finrank K U
  rw [← enlarged_dim L U]
  apply Submodule.finrank_mono
  unfold spanAt joint
  apply Finset.sup_le
  intro i _
  rw [assembled,map_sum]
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul,LinearMap.smul_apply,action_up]
  apply Submodule.smul_mem
  have hj : LinearMap.range (Joint.action c Z (rearrange c Z y (i,j))) ≤ U :=
    Finset.le_sup (f:=fun k => LinearMap.range (Joint.action c Z (rearrange c Z y k))) (mem_univ _)
  have hk := enlarge_mono L hj
  rw [← lifted_range] at hk
  exact hk ⟨x,rfl⟩

theorem mean [Infinite L] [Fintype K] [Fintype (Kernel c Z)]
    (a : Rounds d n c → Kernel c (lift L Z)) :
    let w := dimAt c (lift L Z) a univ
    (∑ b : Data c Z, (w - dimAt c Z b univ)) * 64 ≤ Fintype.card (Data c Z) * w := by
  classical
  intro w
  obtain ⟨u,hu⟩ := six_injective (K:=K) (L:=L)
  let G := concat (Joint.action c (lift L Z)) (univ : Finset (Rounds d n c))
  obtain ⟨x,hx⟩ := assemble_surjective L c Z a
  have rank (y : Keys c Z → L) : finrank L (LinearMap.range ((G.comp (assemble L c Z)) y)) =
      dimAt c (lift L Z) (assemble L c Z y) univ := by
    rw [LinearMap.comp_apply]
    unfold G
    rw [concat_range]
    rfl
  have h := Grid.linear_grid_index (six u) hu (G.comp (assemble L c Z)) x
    ((rank x).trans (show dimAt c (lift L Z) (assemble L c Z x) univ = w by rw [hx]))
  have le : 64 ≤ Fintype.card (Fin 6 → K) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left Fintype.one_lt_card 6
  rw [← (rearrange c Z).sum_comp (fun b => w - dimAt c Z b univ),
    ← Fintype.card_congr (rearrange c Z)]
  apply le_trans _ h
  apply Nat.mul_le_mul _ le
  apply sum_le_sum
  intro y _
  rw [rank]
  exact Nat.sub_le_sub_left (assembled_rank c Z u y) w

theorem half {T : Type} [Fintype T] {w : ℕ} {γ : ℝ} (hw : 1 ≤ w)
    (hg : γ ≤ 31/32) (f : T → ℕ)
    (h : (∑ x, (w - f x)) * 64 ≤ Fintype.card T * w) :
    Nat.card T ≤ 2 * Nat.card {x : T // γ*w ≤ (f x : ℝ)} := by
  classical
  let good : T → Prop := fun x => γ*w ≤ (f x : ℝ)
  have each (x : T) : w ≤ (if good x then 1 else 0) * w + (w-f x)*32 := by
    split
    · omega
    rename_i bad
    have e : (f x:ℝ) < γ*w := lt_of_not_ge bad
    have t : (f x:ℝ)*32 ≤ 31*w := by
      linarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg w)]
    have t' : f x * 32 ≤ 31*w := by exact_mod_cast t
    omega
  have z := sum_le_sum (s:=univ) (fun x _ => each x)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_mul,← sum_mul,sum_boole,Nat.cast_id] at z
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply le_of_mul_le_mul_right _ (show 0 < w from hw)
  rw [mul_assoc]
  let m := (univ.filter good).card
  change Fintype.card T*w ≤ m*w + (∑ x, (w-f x)) * 32 at z
  change Fintype.card T*w ≤ 2*(m*w)
  omega

theorem good_count [Infinite L] [Fintype K] (Z : Test K d n (size d n)) (hd : 1 ≤ d)
    (a : Rounds d n c → Kernel c (lift L Z))
    (hw : 1 ≤ dimAt c (lift L Z) a univ) :
    Fintype.card K ^ ((6*samples d n c)*finrank K (Kernel c Z)) ≤
      2 * Nat.card (goodTuples c Z (dimAt c (lift L Z) a univ)) := by
  classical
  let _ := Fintype.ofFinite (Kernel c Z)
  have tau : 3/10 ≤ weight c (d+2:ℕ) :=
    (Research.ratio_small (show (3:ℝ) ≤ ((d+2:ℕ):ℝ) by exact_mod_cast (show 3 ≤ d+2 by omega)) c).2
  have g : threshold d c ≤ 31/32 := by unfold threshold; linarith
  have b := half hw g (fun x : Data c Z => dimAt c Z x univ) (mean c Z a)
  apply le_trans _ b
  unfold Data
  rw [Nat.card_fun,Module.natCard_eq_pow_finrank (K:=K) (V:=Kernel c Z),← pow_mul,
    Nat.card_eq_fintype_card (α:=K),Nat.card_eq_fintype_card (α:=Batch d n c)]
  simp only [Batch,Fintype.card_prod,Fintype.card_fin]
  apply le_of_eq
  congr 1
  ring


set_option maxHeartbeats 800000 in
theorem survey_field [Fintype K] (hd : 1 ≤ d)
    (test : 1512 ≤ Research.eta c (d+2:ℕ) ^ n * weight c (d+2:ℕ) ^ 4) :
    Sampling K d n c := by
  classical
  intro B
  let E := AlgebraicClosure K
  let Z := B.val
  let A := lift E Z
  have eq : finrank E (LinearMap.range A) = finrank K (LinearMap.range Z) := by
    rw [show A = lift E Z from rfl,lifted_range,enlarged_dim]
  have ek : finrank E (Kernel c A) = finrank K (Kernel c Z) := by
    rw [show A = lift E Z from rfl,kernel_up,enlarged_dim]
  have ha : A ≠ 0 := by
    intro e
    have ht := rank_pos B.property.1
    rw [e, LinearMap.range_zero, finrank_bot] at eq
    exact (Nat.not_succ_le_zero 0) (ht.trans eq.ge)
  have hk : Kernel c A ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at ek
    exact B.property.2 (Submodule.finrank_eq_zero.mp ek.symm)
  have npos : 0 < samples d n c := by
    have e := (scales hd c test).2.2.1
    exact Nat.succ_le_iff.mp (by exact_mod_cast e)
  let : Nonempty (Rounds d n c) := ⟨⟨0,npos⟩⟩
  obtain ⟨a,i,z,p⟩ := profile (I:=Rounds d n c) c A hd
  let v := finrank E (LinearMap.range (Joint.action c A (a i)))
  let w := dimAt c A a univ
  obtain ⟨hv,upper⟩ := top_rank hk p
  have hp : 1 ≤ w := by
    have b : v + (Fintype.card (Rounds d n c) - 1) * z ≤ w := p.first (a i)
    exact hv.trans ((Nat.le_add_right _ _).trans b)
  have ht : w + finrank K (LinearMap.range Z) ≤ size d n := by
    rw [← eq, add_comm]
    exact (Nat.add_le_add_left (Submodule.finrank_mono p.contained) _).trans_eq
      (A.finrank_range_add_finrank_ker.trans (word_dim E d n))
  have hb := profile_budget hd test ha hk p
  rw [eq,ek] at hb
  refine ⟨v,w,hv,?_,hp,ht,?_,hb,good_count c Z hd a hp⟩
  · apply (Submodule.finrank_le _).trans_eq
    exact word_dim E d n
  intro b
  rw [← transfer_rank E c Z b]
  exact upper _


end IntegralSlices.Change
