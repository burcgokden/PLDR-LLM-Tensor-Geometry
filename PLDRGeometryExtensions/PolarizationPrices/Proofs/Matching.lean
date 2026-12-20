module
public import Proofs.Hash

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}

open scoped Classical

/-- Integer vector weights, with the third weight determined by the first two. -/
def Tight (x : E → A) (y : E → B) (z : E → C) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : A → I → ℤ) (b : B → I → ℤ),
    (∀ i j, a (x i) = a (x j) → b (y i) = b (y j) → i = j) ∧
    ∀ i j, z i = z j → a (x i) + b (y i) = a (x j) + b (y j)

def copies (f : E → A) (n : ℕ) (w : Fin n → E) := fun i => f (w i)

variable [Fintype E]

lemma reduce {x : E → A} {y : E → B} {z : E → C} (h : Tight x y z) :
    ∃ L : ℕ, 0 < L ∧ ∀ p : ℕ, L ≤ p →
      ∃ (I : Type) (_ : Fintype I) (a : A → I → ZMod p) (b : B → I → ZMod p),
        (∀ i j, a (x i) = a (x j) → b (y i) = b (y j) → i = j) ∧
        ∀ i j, z i = z j → a (x i) + b (y i) = a (x j) + b (y j) := by
  obtain ⟨I,_,a,b,hi,hc⟩ := h
  let size (q : E × E × I) := (a (x q.1) q.2.2 - a (x q.2.1) q.2.2).natAbs +
    (b (y q.1) q.2.2 - b (y q.2.1) q.2.2).natAbs
  let L := (∑ q, size q)+1
  refine ⟨L,Nat.succ_pos _,?_⟩
  intro p hp
  have inj (m n : ℤ) (h : (m-n).natAbs < p) (he : (m : ZMod p) = n) : m=n := by
    have hd : (p:ℤ) ∣ m-n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [he])
    by_contra hn
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))
      (show p ∣ (m-n).natAbs by simpa using Int.natAbs_dvd_natAbs.mpr hd)).not_gt h
  have bound (i j : E) (k : I) : size (i,j,k) < p := by
    exact lt_of_le_of_lt (single_le_sum (f:=size) (fun _ _ => Nat.zero_le _) (mem_univ _))
      (lt_of_lt_of_le (Nat.lt_succ_self _) hp)
  refine ⟨I,inferInstance,fun i k => (a i k : ZMod p),fun j k => (b j k : ZMod p),?_,?_⟩
  · intro i j ha hb
    refine hi i j (funext fun k => inj _ _ ?_ (congrFun ha k))
      (funext fun k => inj _ _ ?_ (congrFun hb k))
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) (bound i j k)
    · exact lt_of_le_of_lt (Nat.le_add_left _ _) (bound i j k)
  · intro i j he
    funext k
    have h1 := congrArg (fun m : ℤ => (m:ZMod p)) (congrFun (hc i j he) k)
    simpa using h1

lemma degree_words (x : E → A) (n : ℕ) (a : Fin n → A) :
    degree (copies x n) a = ∏ i, degree x (a i) := by
  have hb {U : Type} [Fintype U] (f : U → A) (i : A) :
      degree f i = ∑ u, if f u = i then 1 else 0 := by simp [degree]
  simp_rw [hb]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => E) (fun i u => if x u = a i then 1 else 0)]
  rw [show degree (copies x n) a =
    ∑ w, if copies x n w = a then 1 else 0 by simp [degree];congr 1;ext;simp]
  apply sum_congr rfl
  intro w _
  by_cases h : copies x n w = a
  · rw [ite_eq_left h]
    symm; exact prod_eq_one fun i _ => ite_eq_left (congrFun h i)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    symm; exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma matching {x : E → A} {y : E → B} {z : E → C} (h : Tight x y z)
    {D : ℕ} (hd : 0 < D)
    (hx : ∀ a, degree x a ≤ D) (hy : ∀ b, degree y b ≤ D) (hz : ∀ c, degree z c ≤ D) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ,
      ∃ s : Finset (Fin n → E), induced (copies x n) (copies y n) (copies z n) s ∧
        (Fintype.card E:ℝ)^n * Real.exp (-4 * Real.sqrt (Real.log (L * (D:ℝ)^n))) ≤
          s.card * (288 * (L * (D:ℝ)^n)) := by
  obtain ⟨L,hL,hk⟩ := reduce h
  refine ⟨L,hL,?_⟩
  intro n
  let r := L * D^n
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (6*r) (by positivity)
  let _ : Fact p.Prime := ⟨hp⟩
  have hld : L ≤ r := Nat.le_mul_of_pos_right _ (by positivity)
  have hrd : D^n ≤ r := Nat.le_mul_of_pos_left _ hL
  obtain ⟨I,_,a,b,hi,hc⟩ := hk p (by omega)
  let f (w : Fin n → A) := fun k : Fin n × I => a (w k.1) k.2
  let g (w : Fin n → B) := fun k : Fin n × I => b (w k.1) k.2
  have deg (U : Type) (P : E → U) (hP : ∀ i, degree P i ≤ D)
      (w : Fin n → U) : degree (copies P n) w ≤ D^n := by
    rw [degree_words]
    simpa using prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun i _ => hP (w i))
  obtain ⟨S,hS,hm⟩ := large_free r p (by omega)
  obtain ⟨s,hs,ht⟩ := extract (copies x n) (copies y n) (copies z n) f g
    (by
      intro i j ha hb
      exact funext fun k => hi (i k) (j k) (funext fun l => congrFun ha (k,l))
        (funext fun l => congrFun hb (k,l)))
    (by
      intro i j he
      exact funext fun k => congrFun (hc (i k.1) (j k.1) (congrFun he k.1)) k.2)
    (by
      intro i
      rw [ZMod.card]
      have hb := degree_bound (copies x n) (copies y n) (copies z n) i
      have h1 := deg A x hx (copies x n i)
      have h2 := deg B y hy (copies y n i)
      have h3 := deg C z hz (copies z n i)
      omega) S hS
  refine ⟨s,hs,?_⟩
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at ht
  have ht' : (Fintype.card E:ℝ)^n * S.card ≤ 2*s.card*(p:ℝ)^2 := by exact_mod_cast ht
  have hp' : (p:ℝ) ≤ 12*r := by exact_mod_cast (show p ≤ 12*r by omega)
  rw [show (L:ℝ) * (D:ℝ)^n = (r:ℝ) by simp [r]]
  change (Fintype.card E:ℝ)^n * Real.exp (-4*Real.sqrt (Real.log r)) ≤ s.card*(288*(r:ℝ))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<r by positivity)
  calc
    _ = (Fintype.card E:ℝ)^n * (r * Real.exp (-4*Real.sqrt (Real.log r))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans ht'
    _ ≤ 2*(s.card:ℝ)*(12*r)^2 := by gcongr
    _ = _ := by ring

end PLGAPrice
