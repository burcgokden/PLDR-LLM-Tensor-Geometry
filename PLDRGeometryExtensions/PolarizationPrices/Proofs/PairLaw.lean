module
public import Proofs.PriceData
public import Proofs.Entropy
public import SliceCore.Source
public import SliceCore.RestrictedImage

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}
open Real IntegralSlices
open scoped Classical
variable {d : ℕ} {c : Bool}

lemma tight_pairs (d : ℕ) (c : Bool) : Tight (@fst d c) snd pair := by
  let a (i : Index d) := fun j => if i=j then (1:ℤ) else 0
  have inj : Function.Injective a := by
    intro i j h
    by_contra hn
    have hh := congrFun h j; simp [a,hn] at hh
  refine ⟨Index d,inferInstance,a,a,fun i j hx hy => Subtype.ext
    (Prod.ext (inj hx) (inj hy)),?_⟩
  intro i j h
  have he : s(fst i,snd i) = s(fst j,snd j) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2,add_comm]

def table (d : ℕ) (c : Bool) : Tri (Index d) (Index d) (Slot d c) :=
  fun i j b => if s(i,j) = b.val then 1 else 0

lemma pair_support (d : ℕ) (c : Bool) : support (table d c) fst snd pair := by
  intro i j b
  simp only [table,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
  constructor
  · intro h
    have he : ¬(c = true ∧ s(i,j) = s(0,0)) := by rw [h]; exact b.property
    exact ⟨⟨(i,j),he⟩,rfl,rfl,Subtype.ext h⟩
  · rintro ⟨e,rfl,rfl,rfl⟩;rfl

lemma joint_symm (u v : ℝ) (i j : Index d) :
    joint d c u v i j = joint d c u v j i := by
  simp only [joint,and_comm (a:=i=0),or_comm (a:=i=0),eq_comm (a:=i) (b:=j)]

lemma edge_sum (g : Cell d → ℝ) (c : Bool) (hg : c=true → g (0,0)=0) :
    ∑ e : Edge d c, g e.val = ∑ i, ∑ j, g (i,j) := by
  rw [← Fintype.sum_prod_type]
  let p (m : Cell d) := ¬(c = true ∧ s(m.1,m.2) = s(0,0))
  have h := Fintype.sum_subtype_add_sum_subtype p g
  have e : (∑ i : {m // ¬p m}, g i.val) = 0 := by
    apply sum_eq_zero
    rintro ⟨⟨i,j⟩,he⟩ _
    simp [p] at he
    obtain ⟨hc,rfl,rfl⟩ := he
    exact hg hc
  rw [e,add_zero] at h
  exact h

lemma marginals (d : ℕ) (c : Bool) (u v : ℝ) (i : Index d) :
    marginal (orient d c u v) fst i = ∑ j, joint d c u v i j ∧
    marginal (orient d c u v) snd i = ∑ j, joint d c u v i j := by
  have h1 := edge_sum (fun p : Cell d => if p.1=i then joint d c u v p.1 p.2 else 0)
    c (by intro h; simp [h,joint])
  have h2 := edge_sum (fun p : Cell d => if p.2=i then joint d c u v p.1 p.2 else 0)
    c (by intro h; simp [h,joint])
  constructor
  · refine Eq.trans ?_ (h1.trans ?_)
    · exact sum_congr rfl fun e _ => by by_cases h : e.val.1=i <;> simp [orient,fst,snd,h]
    rw [sum_comm];simp
  · refine Eq.trans ?_ (h2.trans ?_)
    · exact sum_congr rfl fun e _ => by by_cases h : e.val.2=i <;> simp [orient,fst,snd,h]
    simp only [sum_ite_eq',mem_univ,ite_true]
    exact sum_congr rfl fun _ _ => joint_symm _ _ _ _

lemma row_zero (d : ℕ) (c : Bool) (u v : ℝ) :
    ∑ j, joint d c u v 0 j = ((d:ℝ)+1+(if c then 0 else 2))*u := by
  have h (j : Index d) : joint d c u v 0 j = u + if j=0 then (if c then -u else u) else 0 := by
    by_cases hj : j=0 <;> cases c <;> simp [joint,hj,eq_comm]
    ring
  simp only [h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  cases c <;> simp [Index] <;> ring

lemma row_pos (c : Bool) (u v : ℝ) (i : Index d) (hi : i ≠ 0) :
    ∑ j, joint d c u v i j = u + ((d:ℝ)+2)*v := by
  have h (j : Index d) : joint d c u v i j =
      v + (if j=0 then u-v else 0) + (if j=i then v else 0) := by
    by_cases hj : j=0
    · subst j; simp [joint,hi,Ne.symm hi]
    by_cases hij : j=i
    · subst j;simp [joint,hi];ring
    · simp [joint,hi,hj,hij,Ne.symm hij]
  simp only [h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  simp [Index];ring

lemma onto_pair (b : Slot d c) : ∃ e : Edge d c, pair e = b := by
  obtain ⟨⟨i,j⟩,h⟩ := Sym2.mk_surjective b.val
  change s(i,j)=b.val at h
  exact ⟨⟨(i,j),show ¬(c=true ∧ s(i,j)=s(0,0)) by rw [h]; exact b.property⟩,Subtype.ext h⟩

lemma pair_mass (u v : ℝ) (e : Edge d c) :
    marginal (orient d c u v) pair (pair e) = 2*(if fst e=0 ∨ snd e=0 then u else v) := by
  obtain ⟨⟨i,j⟩,hij⟩ := e
  let w := if i=0 ∨ j=0 then u else v
  have hne : ¬(c=true ∧ i=0 ∧ j=0) := by simpa using hij
  let g := fun p : Cell d => if s(p.1,p.2)=s(i,j) then joint d c u v p.1 p.2 else 0
  have hg := edge_sum g c (by intro h; simp [g,h,joint])
  have he (k l : Index d) : g (k,l) =
      (if k=i ∧ l=j then w else 0) + (if k=j ∧ l=i then w else 0) := by
    by_cases h : s(k,l)=s(i,j)
    · rcases Sym2.eq_iff.mp h with h|h
      · obtain ⟨rfl,rfl⟩ := h
        by_cases he : k=l
        · subst l
          simp only [and_self] at hne
          simp only [g,ite_true,joint,w,and_self,ite_eq_right hne]
          ring
        · simp [g,w,joint,hne,he]
      · obtain ⟨rfl,rfl⟩ := h
        by_cases he : k=l
        · subst l
          simp only [and_self] at hne
          simp only [g,ite_true,joint,w,and_self,ite_eq_right hne]
          ring
        · simp only [g,h,ite_true,joint_symm u v k l]
          simp [w,joint,hne,he,Ne.symm he]
    · have hh := mt Sym2.eq_iff.mpr h
      simp [g,show ¬(k=i ∧ l=j) from fun e => hh (.inl e),
        show ¬(k=j ∧ l=i) from fun e => hh (.inr e)]
  refine Eq.trans ?_ (hg.trans ?_)
  · apply sum_congr rfl
    intro e _
    simp only [g,pair,orient,fst,snd,Subtype.ext_iff]
  · simp only [he,sum_add_distrib,ite_and,fst,snd]
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [w,two_mul,hi,hj]

end PLGAPrice
