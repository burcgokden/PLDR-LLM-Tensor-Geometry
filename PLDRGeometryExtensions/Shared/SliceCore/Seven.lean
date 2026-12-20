module

public import SliceCore.Even

/-! Upgrade an ordinary three-label construction to a centered seven-label
one. Seven kernel vectors control the three deleted corners and the two
boundary entries in each of two shifted pairs. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Seven
open Matrix Finset IntegralSlices.Path
variable {d k : ℕ} {Q : Type} [Fintype Q]
abbrev I (d : ℕ) := Index d
abbrev Fam (d : ℕ) := Fin 3 → Matrix (Index d) (Index d) ℤ

def Symmetric (F : Fam d) : Prop := ∀ j, (F j)ᵀ = F j

def eval (A : Fin 3 → Q → Index d → ℤ) (F : Fam d) :=
  ∑ j, Matrix.of (A j) * F j

def read (p : Bool → Index d) (F : Fam d) : Fin 7 → ℤ :=
  ![F 0 0 0, F 1 0 0, F 2 0 0, F 0 (p false) 0, F 0 (p false) 1,
    F 0 (p true) 0, F 0 (p true) 1]

def shear (d : ℕ) (a b : Index d) : Matrix (Index d) (Index d) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 ∨ j = a ∨ j = b then 1 else 0)
    else if i = j then -1 else 0

def change (P : Matrix (Index d) (Index d) ℤ) (F : Fam d) : Fam d :=
  fun j => P * F j * Pᵀ

def altered (A : Fin 3 → Q → Index d → ℤ) (P : Matrix (Index d) (Index d) ℤ) :=
  fun j u x => (Matrix.of (A j) * P) u x

omit [Fintype Q] in
theorem change_eval (A : Fin 3 → Q → Index d → ℤ) (P : Matrix (Index d) (Index d) ℤ)
    (hp : P*P = 1) (F : Fam d) :
    eval (altered A P) (change P F) = eval A F * Pᵀ := by
  unfold eval
  rw [Matrix.sum_mul]
  apply sum_congr rfl
  intro j _
  change (Matrix.of (A j) * P) * (P * F j * Pᵀ) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc P,← Matrix.mul_assoc P,hp,one_mul,Matrix.mul_assoc]

theorem ordinary (e : Letters k ≃ Index d) (T : Matrix (Outputs k) (Index d) ℤ) :
    ∃ F : Fam d, Symmetric F ∧ eval (terminal e) F = T := by
  obtain ⟨z,hz⟩ := terminal_solve e (fun u y => T u y)
  let F : Fam d := fun j => Matrix.of fun x y => ∑ o, block d false o x y * z j o
  refine ⟨F,fun j => ?_,?_⟩
  · ext i a
    simp only [Matrix.transpose_apply,F,of_apply,block]
    rw [show s(a,i) = s(i,a) from Sym2.eq_swap]
  · ext u y
    simpa only [eval,Matrix.sum_apply,Matrix.mul_apply,Matrix.of_apply,action,F] using hz u y

omit [Fintype Q] in
theorem corrected (A : Fin 3 → Q → Index d → ℤ) (p : Bool → Index d)
    (K : Fin 7 → Fam d) (hs : ∀ i, Symmetric (K i)) (hk : ∀ i, eval A (K i) = 0)
    (hr : ∀ i j, read p (K i) j = if i=j then 1 else 0)
    (F : Fam d) (hf : Symmetric F) (t : Fin 7 → ℤ) :
    ∃ Z : Fam d, Symmetric Z ∧ eval A Z = eval A F ∧ read p Z = t := by
  let a := fun i => t i - read p F i
  let Z : Fam d := fun j => F j + ∑ i, a i • K i j
  refine ⟨Z,fun j => ?_,?_,?_⟩
  · simp only [Z,Matrix.transpose_add,Matrix.transpose_sum,Matrix.transpose_smul,hf j,
      fun i => hs i j]
  · simp only [eval,Z,Matrix.mul_add,Matrix.mul_sum,Matrix.mul_smul,Finset.sum_add_distrib]
    rw [add_eq_left,Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.smul_sum]
    exact congrArg (a i • ·) (hk i) |>.trans (smul_zero _)
  · have h (j : Fin 7) : read p Z j = read p F j + ∑ i, a i * read p (K i) j := by
      fin_cases j <;> simp only [read,Z,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] <;> rfl
    funext j
    rw [h]
    simp [hr,mul_ite,a]

theorem prescribe (e : Letters k ≃ Index d) (P : Matrix (Index d) (Index d) ℤ)
    (hp : P*P = 1) (p : Bool → Index d) (K : Fin 7 → Fam d)
    (hs : ∀ i j x y, K i j x y = K i j y x)
    (hk : ∀ (i : Fin 7) (u : Outputs k) (y : Index d),
      ∑ j, ∑ x, terminal e j u x * K i j x y = 0)
    (hr : ∀ i j, read p (change P (K i)) j = if i=j then 1 else 0)
    (T : Outputs k → Index d → ℤ) (f g : Bool → ℤ) :
    ∃ z : Fin 3 → Slot d true → ℤ,
      (∀ u y, action (block d true) (altered (terminal e) P) z u y = T u y) ∧
      ∀ b, (∑ o, block d true o (p b) 0 * z 0 o) = f b ∧
        (∑ o, block d true o (p b) 1 * z 0 o) = g b := by
  obtain ⟨F,hf,he⟩ := ordinary e (Matrix.of T * Pᵀ)
  have sym (L : Fam d) (h : Symmetric L) : Symmetric (change P L) := by
    intro j
    simp [change,Matrix.transpose_mul,h j,Matrix.mul_assoc]
  have sk (i : Fin 7) : Symmetric (change P (K i)) := by
    apply sym
    intro j
    ext x y
    exact hs i j y x
  have nk (i) : eval (altered (terminal e) P) (change P (K i)) = 0 := by
    have h : eval (terminal e) (K i) = 0 := by
      ext u y
      simpa only [eval,Matrix.sum_apply,Matrix.mul_apply,Matrix.of_apply,Matrix.zero_apply] using hk i u y
    rw [change_eval _ _ hp,h,Matrix.zero_mul]
  obtain ⟨Z,hz,ee,er⟩ := corrected _ p _ sk nk hr (change P F) (sym _ hf)
    ![0,0,0,f false,g false,f true,g true]
  have hz0 : ∀ j, Z j 0 0 = 0 := by
    intro j
    fin_cases j
    · exact congrFun er 0
    · exact congrFun er 1
    · exact congrFun er 2
  choose z h using fun j => encode true (fun x y => Z j x y)
    (fun x y => congrArg (fun M => M y x) (hz j)) (fun _ => hz0 j)
  refine ⟨z,fun u y => ?_,?_⟩
  · rw [change_eval _ _ hp,he,Matrix.mul_assoc,← Matrix.transpose_mul,hp,
        Matrix.transpose_one,Matrix.mul_one] at ee
    simpa only [action,h,eval,Matrix.sum_apply,Matrix.mul_apply,Matrix.of_apply] using
      congrArg (fun M => M u y) ee
  · intro b
    rw [h,h]
    cases b
    · exact ⟨congrFun er 3,congrFun er 4⟩
    · exact ⟨congrFun er 5,congrFun er 6⟩


/-- The row before each shifted pair receives an additional contribution from
label zero. Its two constrained entries are set using the kernel vectors. -/
theorem extend (A : Fin 3 → Q → Index d → ℤ) (p : Bool → Index d)
    (ha : ∀ (T : Q → Index d → ℤ) (f g : Bool → ℤ),
      ∃ z : Fin 3 → Slot d true → ℤ,
      (∀ u y, action (block d true) A z u y = T u y) ∧
      ∀ b, (∑ o, block d true o (p b) 0 * z 0 o) = f b ∧
        (∑ o, block d true o (p b) 1 * z 0 o) = g b) :
    Rect (block d true) 7 (Fintype.card Q + 2*(d+3)) := by
  let J := Fin 3 ⊕ Bool × Bool
  let U := Q ⊕ Bool × Option (Index d)
  let B (j : J) (u : U) (x : Index d) : ℤ :=
    match j, u with
    | .inl i, .inl q => A i q x
    | .inl i, .inr (b,none) => if i=0 ∧ x=p b then 1 else 0
    | .inr (b,a), .inr (b',u') =>
      if b=b' then shiftPair (Equiv.refl _) a u' x else 0
    | _,_ => 0
  suffices Covers (block d true) J U from this.rect (by simp [J]) (by simp [U,Index])
  refine ⟨B,fun T => ?_⟩
  obtain ⟨z,hz,hb⟩ := ha (fun u => T (.inl u))
    (fun b => T (.inr (b,none)) 0)
    (fun b => T (.inr (b,none)) 1 - T (.inr (b,some 0)) 0)
  let v (b : Bool) (y : Index d) :=
    T (.inr (b,none)) y - ∑ o, block d true o (p b) y * z 0 o
  let D (b : Bool) (t : Cell d) := T (.inr (b,some t.1)) t.2
  have ok (b : Bool) : low (v b) (D b) 0 0 = 0 ∧ high (v b) (D b) 0 0 = 0 := by
    have h0 : v b 0 = 0 := by simp [v,(hb b).1]
    have h1 : v b 1 = D b (0,0) := by simp [v,D,(hb b).2]
    simpa [low,high,up,front,Fin.ext_iff] using And.intro (sub_eq_zero.mpr h1.symm) h0
  choose w hw using fun b => solve_pair (c:=true) (Equiv.refl (Index d)) (v b) (D b)
    (fun _ => ok b)
  refine ⟨Sum.elim z (fun x => w x.1 x.2),?_⟩
  rintro (q|⟨b,_|i⟩) y
  · simpa [action,J,B,Fintype.sum_sum_type] using hz q y
  · have e := (hw b y).1
    unfold v at e
    rw [eq_sub_iff_add_eq'] at e
    simpa [action,J,B,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,ite_and] using e
  · simpa [action,J,B,D,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul] using (hw b y).2 i

end IntegralSlices.Seven
