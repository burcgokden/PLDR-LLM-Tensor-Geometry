module
public import Proofs.PrimeLower
public import SliceCore.LocalGlobal
public import SliceCore.Pencil

@[expose] public section
noncomputable section
namespace BilinearRates
open Matrix Finset Filter Topology
open Module
open scoped Classical Kronecker
variable {K I J L A B C D T : Type}

open IntegralSlices.Pencil
variable [Fintype I] [Fintype J] [Fintype L] {m : ℕ}

section
variable [DecidableEq I]

lemma choose_minor (A : Matrix I J ℤ) (h : good 2 A) :
    ∃ j : I ↪ J, (A.submatrix id j).det ≠ 0 := by
  let M := reduce 2 A
  have hr : M.rank = Fintype.card I := mulVec_surjective_iff_rank_eq_card.mp
    (mulVec_surjective_iff_exists_right_inverse.mpr h)
  obtain ⟨i,j,he⟩ := pivot M hr
  let e := Equiv.ofBijective i ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨i.injective,Fintype.card_fin _⟩)
  let k := e.symm.toEmbedding.trans j
  have h' : IsUnit (M.submatrix id k) := by
    have hh := (isUnit_submatrix_equiv e.symm e.symm).mpr he
    have ee : (M.submatrix i j).submatrix e.symm e.symm = M.submatrix id k := by
      ext x y
      change M (e (e.symm x)) (j (e.symm y)) = M x (j (e.symm y))
      rw [Equiv.apply_symm_apply]
    rwa [ee] at hh
  refine ⟨k,fun hz => ?_⟩
  have hc := congrArg (Int.castRingHom (ZMod 2)) hz
  rw [RingHom.map_det,map_zero] at hc
  exact ((isUnit_iff_isUnit_det _).mp h').ne_zero hc

lemma exceptional (A : Matrix I J ℤ) (h : good 2 A) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ ∀ p, p.Prime → p ∉ S → good p A := by
  obtain ⟨j,hj⟩ := choose_minor A h
  let D : Matrix J I ℤ := (1 : Matrix J J ℤ).submatrix (Equiv.refl J) j
  have he : A*D = A.submatrix id j := mul_submatrix_one (Equiv.refl J) j A
  refine ⟨(A*D).det.natAbs.primeFactors,fun p hp => (Nat.mem_primeFactors.mp hp).1,?_⟩
  intro p hp hn
  refine IntegralSlices.Pencil.right hp A D (fun hdiv => hn (Nat.mem_primeFactors.mpr
    ⟨hp,hdiv,?_⟩))
  rw [he]
  exact Int.natAbs_ne_zero.mpr hj

omit [Fintype I] in
lemma good_ext {A : Matrix I J ℤ} {p : ℕ} [Fintype T] (j : T → J)
    (h : good p (A.submatrix id j)) : good p A := by
  obtain ⟨Y,hY⟩ := h
  let D : Matrix J T (ZMod p) := (1 : Matrix J J (ZMod p)).submatrix (Equiv.refl J) j
  refine ⟨D * Y,?_⟩
  rw [← Matrix.mul_assoc,show reduce p A * D = (reduce p A).submatrix id j from
    mul_submatrix_one (Equiv.refl J) j _]
  exact hY

end

omit [Fintype L] in
lemma reduce_system (F : Tensor ℤ I I L) (a : Fin m → I × I → ℤ) (p : ℕ) :
    reduce p (system F a) = system (reduction F p) (fun t x => (a t x : ZMod p)) := by
  ext x y
  simp [reduce,system,reduction,changeRing]

lemma crt_labels (F : Tensor ℤ I I L)
    (h : ∀ p : ℕ, p.Prime → splits (reduction F p) m)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    ∃ a : Fin m → I × I → ℤ, ∀ p ∈ S, good p (system F a) := by
  choose g hg using fun p (hp : p ∈ S) => h p (hs p hp)
  let z (t : Fin m) (x : I × I) (p : ℕ) := if hp : p ∈ S then (g p hp t x).val else 0
  choose k hk using fun t x => crt S hs (z t x)
  let a (t : Fin m) (x : I × I) := (k t x : ℤ)
  refine ⟨a,?_⟩
  intro p hp
  have : Fact p.Prime := ⟨hs p hp⟩
  have eq : (fun t x => (a t x : ZMod p)) = g p hp := by
    funext t x
    simp [a,hk,z,hp]
  unfold good
  rw [reduce_system,eq]
  exact hg p hp

theorem patch (F : Tensor ℤ I I L) (h : ∀ p : ℕ, p.Prime → splits (reduction F p) m) :
    splits F (2*m) := by
  obtain ⟨a,ha⟩ := crt_labels F h {2} (by simp [Nat.prime_two])
  obtain ⟨S,hs,hout⟩ := exceptional (system F a) (ha 2 (by simp))
  obtain ⟨b,hb⟩ := crt_labels F h S hs
  rw [two_mul]
  let w : Fin (m+m) → I × I → ℤ := Sum.elim a b ∘ finSumFinEquiv.symm
  refine ⟨w,(IntegralSlices.local_global _).mpr ?_⟩
  intro p hp
  by_cases he : p ∈ S
  · let j (z : Fin m × L) := (finSumFinEquiv (Sum.inr z.1 : Fin m ⊕ Fin m),z.2)
    refine good_ext (A:=system F w) (p:=p) j ?_
    have eq : (system F w).submatrix id j = system F b := by
      ext; simp only [system,w,j,submatrix_apply,id_eq,of_apply,Function.comp_apply,
        Equiv.symm_apply_apply];rfl
    rw [eq];exact hb p he
  · let j (z : Fin m × L) := (finSumFinEquiv (Sum.inl z.1 : Fin m ⊕ Fin m),z.2)
    refine good_ext (A:=system F w) (p:=p) j ?_
    have eq : (system F w).submatrix id j = system F a := by
      ext; simp only [system,w,j,submatrix_apply,id_eq,of_apply,Function.comp_apply,
        Equiv.symm_apply_apply];rfl
    rw [eq];exact hout p hp he

end BilinearRates
