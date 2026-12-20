module

public import SliceCore.Split
public import SliceCore.Wide

/-! Centered width seven. Three shifted pairs give 23 rows. We keep 21
and send the two others, along with a scalar times the identity, to a
second factor. This gives 81 + 8 = 89 rows in two factors. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.SevenCube
open Finset Matrix
abbrev I := Index 5
abbrev O := Slot 5 true
abbrev V := block 5 true
abbrev J := Fin 3 × Bool
abbrev Rows := (Fin 3 × I) ⊕ Fin 2

def perm (a : Fin 3) : I → I :=
  ![![0,1,2,3,4,5,6],![1,0,2,3,4,5,6],![1,0,4,5,2,3,6]] a

def p (a : Fin 3) : Equiv.Perm I :=
  ⟨perm a,perm a, (by revert a; decide +kernel), (by revert a; decide +kernel)⟩

def A (a : Fin 3) := shiftPair (p a)

def L (ab : J) (q : Rows) (x : I) : ℤ :=
  match q with
  | .inl (i,u) => if ab.1 = i then A i ab.2 (some u) x else 0
  | .inr i => (if ab.1 = i.succ then A i.succ ab.2 none x else 0) -
               (if ab.1 = 0 then A 0 ab.2 none x else 0)

def R (ab : J) (i x : I) : ℤ :=
  if ab = (0,true) ∧ x = i.rev then 1 else 0

def target (T : Rows → I → ℤ) (a : Fin 3) (x : Cell 5) := T (.inl (a,x.1)) (p a x.2)
def diff (T : Rows → I → ℤ) : Fin 3 → I → ℤ := Fin.cases 0 (fun i => T (.inr i))

def shared (T : Rows → I → ℤ) (c : ℤ) : I → ℤ :=
  let P := target T
  let w := diff T
  ![0,P 0 (0,0),P 1 (1,0) - P 1 (0,1) - w 1 2,
    P 1 (1,1) - P 1 (0,2) + P 1 (2,0) - w 1 3,
    P 2 (1,0) - P 2 (0,1) - w 2 4,
    P 2 (1,1) - P 2 (0,2) + P 2 (2,0) - w 2 5,c]

theorem first (T : Rows → I → ℤ) (c : ℤ) : ∃ z,
    (∀ u y, action V L z u y = T u y) ∧
    ∀ i y, action V R z i y = high (shared T c) (target T 0) i.rev y := by
  let v (a : Fin 3) (y : I) := diff T a y + shared T c y
  have ok (a : Fin 3) :
      low (fun j => v a (p a j)) (target T a) ((p a).symm 0) ((p a).symm 0) = 0 ∧
      high (fun j => v a (p a j)) (target T a) ((p a).symm 0) ((p a).symm 0) = 0 := by
    fin_cases a <;> norm_num [p,perm,low,up,high,front,extend,v,shared,diff,Fin.cases]
  choose z hr hz using fun a => solve_read (c := true) (p a) (fun j => v a (p a j))
    (target T a) (fun _ => ok a)
  have top (a : Fin 3) (y : I) : action V (A a) (z a) none y = v a y := by
    obtain ⟨j,rfl⟩ := (p a).surjective y
    exact (hz a j).1
  refine ⟨fun ab => z ab.1 ab.2, ?_, ?_⟩
  · rintro (⟨a,i⟩ | i) y
    · obtain ⟨j,rfl⟩ := (p a).surjective y
      simpa [action,L,A,target,Fintype.sum_prod_type,ite_mul] using (hz a j).2 i
    · have e : action V (A i.succ) (z i.succ) none y - action V (A 0) (z 0) none y = T (.inr i) y := by
        rw [top,top]
        simp [v,diff]
      simpa [action,L,Fintype.sum_prod_type,ite_mul,sub_mul,Finset.sum_sub_distrib] using e
  · intro i y
    have e : p 0 = Equiv.refl I := by apply Equiv.ext; decide +kernel
    have vv : v 0 = shared T c := by funext a; simp [v,diff]
    simpa [action,R,ite_mul,and_iff_right_iff_imp,ite_and,e,vv] using hr 0 i.rev y

def spare (b : Bool) : Rows := .inl (1,if b then 4 else 3)
abbrev Q := {q : Rows // q ≠ spare false ∧ q ≠ spare true}
def keep (j : J) (q : Q) := L j q.val
def send (j : J) (b : Bool) := L j (spare b)

theorem kept (T : Q → I → ℤ) : ∃ z, ∀ u y, action V keep z u y = T u y := by
  let S (q : Rows) := if h : q ≠ spare false ∧ q ≠ spare true then T ⟨q,h⟩ else 0
  obtain ⟨z,hz,_⟩ := first S 0
  refine ⟨z,fun u y => (hz u.val y).trans ?_⟩
  simp [S,u.property]

theorem reversed (c : ℤ) (i y : I) :
    high ![0,0,0,0,0,0,c] (fun _ : Cell 5 => 0) i.rev y = if i=y then c else 0 := by
  fin_cases i <;> fin_cases y <;> norm_num [high,front,extend,Fin.rev,Fin.ext_iff]

theorem sent (T : Bool → I → ℤ) (c : ℤ) : ∃ z, (∀ u y, action V keep z u y = 0) ∧
    (∀ b y, action V send z b y = T b y) ∧ ∀ i y, action V R z i y = if i=y then c else 0 := by
  let S (q : Rows) := if q = spare false then T false else if q = spare true then T true else 0
  obtain ⟨z,hz,hr⟩ := first S c
  refine ⟨z,fun u y => (hz u.val y).trans ?_,fun b y => (hz (spare b) y).trans ?_,?_⟩
  · simp [S,u.property.1,u.property.2]
  · cases b <;> simp [S,spare,Fin.ext_iff]
  · have zero : target S 0 = (fun _ => 0) := by
      funext x
      simp [target,S,spare]
    have last : shared S c = ![0,0,0,0,0,0,c] := by
      have e : diff S = 0 := by
        funext i j
        cases i using Fin.cases <;> simp [diff,S,spare]
      simp only [shared,e]
      norm_num [target,S,spare,Fin.ext_iff]
    intro i y
    rw [hr,last,zero,reversed]

theorem cardQ : Fintype.card Q = 21 := by
  let s : Finset Rows := {spare false,spare true}
  have h : s.card = 2 := by simp [s,spare,Fin.ext_iff]
  have e : Q ≃ ↥(sᶜ : Finset Rows) :=
    Equiv.subtypeEquivRight (fun q => by simp [s])
  rw [Fintype.card_congr e,Fintype.card_coe,card_compl,h]
  simp [Rows,I,Index]

def D (y : I) : Option I → I → ℤ
  | none, x => if x=y then 1 else 0
  | some i, x => if y=3 ∧ i=1 ∧ x=1 then 1 else 0

theorem second (T : I → Option I → I → ℤ) : ∃ (v : I → Bool → O → ℤ) (c : O → ℤ), ∀ y u w,
    action V (A 1) (v y) u w + ∑ i, D y u i * ∑ b, V b i w * c b = T y u w := by
  let F (y : I) := T y none 2 + T y (some 0) 0 - T y (some 1) 1
  let H (y : I) := T y none 3 - T y (some 1) 0 + T y (some 0) 2 - T y (some 2) 1
  let M (i j : I) := if j=3 then H i else if i=3 then H j else
    if j=2 then F i else if i=2 then F j else if i=1 ∧ j=1 then H 2 - F 3 else 0
  have sym (i j : I) : M i j = M j i := by
    unfold M
    split_ifs <;> simp_all
  obtain ⟨c,hc⟩ := encode (d := 5) true M sym (by norm_num [M])
  let S (y : I) (u : Option I) (w : I) := T y u w - ∑ i, D y u i * M i w
  let P (y : I) (x : Cell 5) := S y (some x.1) (p 1 x.2)
  let v (y j : I) := S y none (p 1 j)
  have ok (y : I) :
      low (v y) (P y) ((p 1).symm 0) ((p 1).symm 0) = 0 ∧
      high (v y) (P y) ((p 1).symm 0) ((p 1).symm 0) = 0 := by
    by_cases h : y = 3
    · subst y
      norm_num [p,perm,low,up,high,front,extend,v,P,S,D,ite_mul]
      norm_num [M,F,H]
      constructor <;> ring
    · norm_num [p,perm,low,up,high,front,extend,v,P,S,D,ite_mul,h]
      norm_num [M,F,H,h]
      constructor <;> ring
  choose z hz using fun y => solve_pair (c := true) (p 1) (v y) (P y) (fun _ => ok y)
  refine ⟨z,c,fun y u w => ?_⟩
  obtain ⟨j,rfl⟩ := (p 1).surjective w
  have e : action V (A 1) (z y) u (p 1 j) = S y u (p 1 j) := by
    cases u with
    | none => exact (hz y j).1
    | some i => exact (hz y j).2 i
  simp only [e,S,V,hc,sub_add_cancel]

theorem two : Rect (joined V V) 6 89 := by
  have middle : Covers V Q (Fin 81) :=
    Covers.labels ((centered_full (d := 5) (by decide)).scale 3)
      (Fintype.equivFinOfCardEq cardQ)
  exact (split_pair keep send R D (A 1) kept sent middle second).rect
    (by simp [J]) (by simp [I,Index])


theorem three : Realizes 5 true 3 (ceiling 5 true 3) := by
  have a : Rect (words V 2) 6 89 := by
    apply Covers.relabel two (finTwoArrowEquiv O).symm (finTwoArrowEquiv I).symm
    intro b x y
    simp [joined,words,Fin.prod_univ_two,finTwoArrowEquiv]
  have b := (a.compose (boosted (d := 5) (by decide) true 89 (by decide))).relabel _ _ (flip_word _ 2)
  exact Rect.realize b (by decide +kernel)

end IntegralSlices.SevenCube
