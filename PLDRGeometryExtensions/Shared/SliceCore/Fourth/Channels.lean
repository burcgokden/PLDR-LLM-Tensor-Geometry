module
public import SliceCore.Fourth.Circuit

/-! Two and four shifted rows at width four. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Circuit
open Finset Four
abbrev VV := joined V V
abbrev II := I × I
abbrev OO := O × O
abbrev Ten := Fin 9 ⊕ Unit

variable {U : Type}

def single (D : U → I → ℤ) (a : Bool → ℤ) (u : U) (y : I) :=
  ∑ b, (∑ x, D u x * A b y x) * a b

theorem pair (D : U → I → ℤ) :
    ∃ B : Port V Bool I U, ∀ a, B.Hit 0 (single D a) := by
  let C (j : Bool) (u : U) (i : I) := ∑ x, D u x * read x j () i
  let B : Port V Bool I U := ⟨A,C,solve⟩
  refine ⟨B,fun a => ?_⟩
  apply Port.hit_sum
  intro b
  apply Port.scale
  obtain ⟨z,hz,h⟩ := element b
  refine ⟨z,hz,?_⟩
  intro u y
  change action V C z u y = ∑ x, D u x * A b y x
  simp_rw [← h]
  simp only [C,action,sum_mul,mul_sum,mul_assoc]
  conv_lhs =>
    arg 2;ext j;arg 2;ext i;rw [sum_comm]
  conv_lhs =>
    arg 2;ext j;rw [sum_comm]
  rw [sum_comm]

def select (D : U × I → I → ℤ) (r : (Unit ⊕ U) × I) (x : I) :=
  Sum.elim (fun _ => if r.2=x then (1:ℤ) else 0) (fun u => D (u,r.2) x) r.1

def double (D : U × I → I → ℤ) (t : Bool → O → ℤ) :=
  contracted V (fun p => single (select D) (fun b => t b p))

theorem control (D : U × I → I → ℤ) (t : Bool → O → ℤ) (y v : I) :
    double D t (.inl ()) (y,v) = action V A t y v := by
  simp only [double,contracted,single,select,Sum.elim_inl,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,action,sum_mul,mul_sum]
  conv_lhs =>
    arg 2;ext x;rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro p _
  ring

def square (D : U × I → I → ℤ) (a : Bool → ℤ) (u : U) (y : II) :=
  ∑ c, (∑ x, ∑ b, (∑ h, D (u,x) h * A b y.1 h) * K c b x y.2) * a c

theorem first (D : U × I → I → ℤ) :
    ∃ B : Port VV Bool Ten U, ∀ a, B.Hit 0 (square D a) := by
  obtain ⟨P,hP⟩ := pair (select D)
  have cov : Covers V I (Fin 9) := centered_full (d:=2) (by decide)
  obtain ⟨Q,_⟩ := plain cov (Unit ⊕ U)
  have all (t : Bool → O → ℤ) : (P.join Q).Hit 0 (double D t) :=
    Port.early Q _ (fun _ => hP _)
  have reach (f : II → ℤ) : ∃ g, (P.join Q).Hit 0 g ∧ ∀ i, g (.inl ()) i = f i := by
    obtain ⟨t,h⟩ := solve (Function.curry f)
    exact ⟨_,all t,fun ⟨y,v⟩ => (control D t y v).trans (h y v)⟩
  obtain ⟨B,hB⟩ := promote (P.join Q) reach
  refine ⟨B,fun a => ?_⟩
  apply Port.hit_sum
  intro c
  apply Port.scale
  choose z hz using fun j => encode true (K c j) (symm c j) (fun _ => corner c j)
  have zero (i : II) : double D z (.inl ()) i = 0 := by
    rw [control]
    simpa only [action,V,hz] using zero_eval c i.1 i.2
  have eq (u : U) (y : II) : double D z (.inr u) y =
      ∑ x, ∑ b, (∑ h, D (u,x) h * A b y.1 h) * K c b x y.2 := by
    unfold double contracted single
    apply sum_congr rfl
    intro x _
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← hz]
    simp only [select,Sum.elim_inr,V,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro i _
    ring
  exact (show (fun u => double D z (.inr u)) = _ from funext fun u => funext (eq u)) ▸
    hB _ (all z) zero

end IntegralSlices.Circuit
