module

public import SliceCore.Spare
public import SliceCore.NineteenCheck

/-! The first three coordinates of the spare row are zero for a homogeneous
right-hand side. Thus the other coordinates can be used independently. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Nineteen
open Finset Matrix IntegralSlices.Path

def e : Vertex 9 ⊕ Edge 9 ≃ I where
  toFun := Sum.elim ![1,2,4,5,6,7,8,9,10,11] ![0,3,12,13,14,15,16,17,18]
  invFun := ![.inr 0,.inl 0,.inl 1,.inr 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,
    .inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8]
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def C := frame e

set_option maxHeartbeats 2000000 in
theorem first_three (z : Fin 3 → O → ℤ) (f : I → ℤ)
    (hf : ∀ u y, action V (frame e) z u y = mark u * f y) :
    f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 := by
  let M (j : Fin 3) (x y : I) := ∑ o, V o x y * z j o
  have sym (j : Fin 3) (x y : I) : M j x y = M j y x := by
    simp [M,V,block,Sym2.eq_swap]
  have zero (j : Fin 3) : M j 0 0 = 0 := by
    apply sum_eq_zero
    intro o _
    have hn : s((0:I),0) ≠ o.val := fun h => o.property ⟨rfl,h.symm⟩
    simp [V,block,hn]
  have h0 (y : I) : M 0 1 y = 0 := by
    have h := hf (0,0) y
    norm_num [action,frame,mark,e,Fin.sum_univ_succ,Pi.single_apply,left,right] at h
    unfold M
    linarith only [h]
  have h1 (y : I) : M 1 1 y+M 0 0 y = 0 := by
    have h := hf (0,1) y
    norm_num [action,frame,mark,e,Fin.sum_univ_succ,Pi.single_apply,left,right] at h
    unfold M
    linarith only [h]
  have h2 (y : I) : M 2 1 y+M 1 0 y = f y := by
    have h := hf (0,2) y
    norm_num [action,frame,mark,e,Fin.sum_univ_succ,Pi.single_apply,left,right] at h
    unfold M
    linarith only [h]
  have h3 (y : I) : M 0 2 y+M 2 0 y = f y := by
    have h := hf (1,0) y
    norm_num [action,frame,mark,e,Fin.sum_univ_succ,Pi.single_apply,left,right] at h
    unfold M
    linarith only [h]
  have h4 (y : I) : M 1 2 y+M 0 0 y+M 0 3 y = 0 := by
    have h := hf (1,1) y
    norm_num [action,frame,mark,e,Fin.sum_univ_succ,Pi.single_apply,left,right] at h
    unfold M
    linarith only [h]
  have h5 (y : I) : M 2 2 y+M 1 3 y = 0 := by
    have h := hf (1,2) y
    norm_num [action,frame,mark,e,Fin.sum_univ_succ,Pi.single_apply,left,right] at h
    unfold M
    linarith only [h]
  have f0 : f 0 = 0 := by
    linarith only [zero 2,h0 0,h0 3,h1 2,h3 0,h4 1,sym 0 0 1,sym 0 1 3,sym 1 2 1,sym 0 2 0]
  have f1 : f 1 = 0 := by
    linarith only [f0,h0 2,h2 0,h3 1,sym 0 1 2,sym 2 0 1,zero 1]
  have f2 : f 2 = 0 := by
    linarith only [h1 3,h2 2,h4 0,h5 1,zero 0,sym 2 1 2,sym 1 0 2,sym 1 1 3,sym 0 0 3]
  exact ⟨f0,f1,f2⟩

end IntegralSlices.Nineteen
