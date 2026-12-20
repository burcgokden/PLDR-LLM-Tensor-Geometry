module
public import SliceCore.Four

/-! Rectangular maps with additional outputs read from their kernels. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Circuit
open Finset
variable {I O J Q U R P K J' Q' : Type} [Fintype I] [Fintype O] [Fintype J]
    [Fintype P] [Fintype K] [Fintype J'] {V : Slice O I} {W : Slice P K}

structure Port (V : Slice O I) (J Q U : Type) [Fintype I] [Fintype O] [Fintype J] where
  main : J → Q → I → ℤ
  side : J → U → I → ℤ
  onto : ∀ f : Q → I → ℤ, ∃ z, ∀ q y, action V main z q y = f q y

def Port.Hit (A : Port V J Q U) (f : Q → I → ℤ) (g : U → I → ℤ) : Prop :=
  ∃ z, (∀ q y, action V A.main z q y = f q y) ∧ (∀ u y, action V A.side z u y = g u y)

theorem Port.origin (A : Port V J Q U) : A.Hit 0 0 :=
  ⟨0,by simp [action],by simp [action]⟩

theorem Port.hit_sum {A : Port V J Q U} {α : Type} (s : Finset α) (f : α → U → I → ℤ)
    (h : ∀ a, A.Hit 0 (f a)) : A.Hit 0 (fun u y => ∑ a ∈ s, f a u y) := by
  choose z hz he using h
  have eq {D : Type} (B : J → D → I → ℤ) (u : D) (y : I) :
      action V B (fun j i => ∑ a ∈ s, z a j i) u y = ∑ a ∈ s, action V B (z a) u y := by
    simp only [action,Finset.mul_sum]
    conv_lhs =>
      arg 2; ext j; arg 2; ext i; rw [sum_comm]
    conv_lhs =>
      arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
  exact ⟨fun j i => ∑ a ∈ s, z a j i,fun q y => by simp [eq,hz],fun u y => by simp [eq,he]⟩

theorem Port.finish (A : Port V J Q U) (h : ∀ g, A.Hit 0 g) : Covers V J (Q ⊕ U) := by
  refine ⟨fun j => Sum.elim (A.main j) (A.side j),fun f => ?_⟩
  obtain ⟨z,hz⟩ := A.onto (fun q => f (.inl q))
  obtain ⟨b,hb,hs⟩ := h (fun u y => f (.inr u) y - action V A.side z u y)
  have lin {D : Type} (B : J → D → I → ℤ) (u : D) (y : I) :
      action V B (z+b) u y = action V B z u y + action V B b u y := by
    simp only [action,Pi.add_apply,mul_add,sum_add_distrib]
  refine ⟨z+b,?_⟩
  rintro (q|u) y
  · change action V A.main _ _ _ = _
    simp [lin,hz,hb]
  change action V A.side _ _ _ = _
  simp [lin,hs]

theorem plain (h : Covers V J Q) (U : Type) :
    ∃ A : Port V J Q U, ∀ t, A.Hit t 0 := by
  obtain ⟨L,h⟩ := h
  refine ⟨⟨L,0,h⟩,fun t => ?_⟩
  obtain ⟨z,hz⟩ := h t
  exact ⟨z,hz,by simp [action]⟩

def combine (A : J → Q → I → ℤ) (B : J' → Q' → I → ℤ) :
    J ⊕ J' → Q ⊕ Q' → I → ℤ :=
  Sum.elim (fun j => Sum.elim (A j) 0) (fun j => Sum.elim 0 (B j))

def Port.add (A : Port V J Q U) (B : Port V J' Q' U) : Port V (J ⊕ J') (Q ⊕ Q') U where
  main := combine A.main B.main
  side := Sum.elim A.side B.side
  onto f := by
    obtain ⟨a,ha⟩ := A.onto (fun q => f (.inl q))
    obtain ⟨b,hb⟩ := B.onto (fun q => f (.inr q))
    refine ⟨Sum.elim a b,?_⟩
    rintro (q|q) y
    · simpa [combine,action,Fintype.sum_sum_type] using ha q y
    simpa [combine,action,Fintype.sum_sum_type] using hb q y

theorem Port.split {A : Port V J Q U} {B : Port V J' Q' U}
    {f : Q ⊕ Q' → I → ℤ} {g h : U → I → ℤ}
    (ha : A.Hit (fun q => f (.inl q)) g) (hb : B.Hit (fun q => f (.inr q)) h) :
    (A.add B).Hit f (g+h) := by
  obtain ⟨a,ea,fa⟩ := ha
  obtain ⟨b,eb,fb⟩ := hb
  refine ⟨Sum.elim a b,?_,?_⟩
  · rintro (q|q) y
    · simpa [add,combine,action,Fintype.sum_sum_type] using ea q y
    simpa [add,combine,action,Fintype.sum_sum_type] using eb q y
  intro u y
  rw [Pi.add_apply,Pi.add_apply,← fa,← fb]
  simp [add,action,Fintype.sum_sum_type]

theorem Port.left {A : Port V J Q U} (B : Port V J' Q' U) {g : U → I → ℤ}
    (ha : A.Hit 0 g) : (A.add B).Hit 0 g := by
  simpa using Port.split (f:=0) ha B.origin

theorem Port.right (A : Port V J Q U) {B : Port V J' Q' U} {g : U → I → ℤ}
    (hb : B.Hit 0 g) : (A.add B).Hit 0 g := by
  simpa using Port.split (f:=0) A.origin hb

variable [Fintype Q]

def Port.join (A : Port V J Q (U × K)) (B : Port W Q R U) :
    Port (joined V W) J R U where
  main := mix A.main B.main
  side := fun j u x => A.side j (u,x.2) x.1 + mix A.main B.side j u x
  onto f := by
    choose b hb using fun y => B.onto (fun q v => f q (y,v))
    choose z hz using fun p => A.onto (fun q y => b y q p)
    refine ⟨fun j o => z o.2 j o.1,?_⟩
    rintro q ⟨y,v⟩
    exact (relay V W _ _ z b hz q y v).trans (hb _ _ _)

def contracted (W : Slice P K) (g : P → U × K → I → ℤ) (u : U) (t : I × K) :=
  ∑ x, ∑ b, g b (u,x) t.1 * W b x t.2

theorem Port.link {A : Port V J Q (U × K)} {B : Port W Q R U}
    (b : I → Q → P → ℤ) (g : P → U × K → I → ℤ)
    (ha : ∀ p, A.Hit (fun q y => b y q p) (g p))
    (f : R → I × K → ℤ) (hb : ∀ y r v, action W B.main (b y) r v = f r (y,v)) :
    (A.join B).Hit f (fun u t => contracted W g u t + action W B.side (b t.1) u t.2) := by
  choose z hz he using ha
  refine ⟨fun j o => z o.2 j o.1,?_,?_⟩
  · rintro r ⟨y,v⟩
    exact (relay V W _ _ z b hz r y v).trans (hb _ _ _)
  rintro u ⟨y,v⟩
  let D := fun x j (_ : Unit) => A.side j (u,x)
  have eq := bonus_join V W D z y v
  have eg : bonus V W D z y v = contracted W g u (y,v) := by
    unfold bonus contracted
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro p _
    rw [← he]
    rfl
  change _ = contracted W g u (y,v) + action W B.side (b y) u v
  rw [← eg,← eq,← relay V W _ _ z b hz]
  simp only [join,D,action,add_mul,sum_add_distrib]

theorem Port.early {A : Port V J Q (U × K)} (B : Port W Q R U)
    (g : P → U × K → I → ℤ) (h : ∀ p, A.Hit 0 (g p)) :
    (A.join B).Hit 0 (contracted W g) := by
  have e := Port.link (A:=A) (B:=B) 0 g h 0 (by simp [action])
  simpa [action] using e


theorem Port.late {A : Port V J Q (U × K)} {B : Port W Q R U}
    (b : I → Q → P → ℤ) (g : U → I × K → ℤ)
    (ha : ∀ p, A.Hit (fun q y => b y q p) 0)
    (hz : ∀ y r v, action W B.main (b y) r v = 0)
    (hb : ∀ y u v, action W B.side (b y) u v = g u (y,v)) :
    (A.join B).Hit 0 g := by
  have e := Port.link (A:=A) (B:=B) b 0 ha 0 hz
  simpa [contracted,hb] using e

theorem Port.pass {A : Port V J Q (U × K)} {B : Port W Q R U}
    (h : ∀ t, A.Hit t 0) (f : R → I × K → ℤ) (g : U → I × K → ℤ)
    (hb : ∀ y, B.Hit (fun q v => f q (y,v)) (fun u v => g u (y,v))) :
    (A.join B).Hit f g := by
  choose b hz he using hb
  have e := Port.link (A:=A) (B:=B) b 0 (fun p => h _) f hz
  simpa [contracted,he] using e

def Port.index (A : Port V J Q U) (e : Q' ≃ Q) : Port V J Q' U where
  main := fun j q => A.main j (e q)
  side := A.side
  onto f := by
    obtain ⟨z,hz⟩ := A.onto (fun q => f (e.symm q))
    exact ⟨z,fun q y => (hz (e q) y).trans (by simp)⟩

omit [Fintype Q] in
theorem Port.rename {A : Port V J Q U} {f : Q' → I → ℤ} {g}
    (e : Q' ≃ Q) (h : A.Hit (fun q => f (e.symm q)) g) :
    (A.index e).Hit f g := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,fun q y => (hz (e q) y).trans (by simp),he⟩

omit [Fintype Q] in
theorem Port.scale {A : Port V J Q U} {f : U → I → ℤ} (h : A.Hit 0 f) (b : ℤ) :
    A.Hit 0 (fun u y => f u y * b) := by
  obtain ⟨z,hz,hf⟩ := h
  have eq {D : Type} (B : J → D → I → ℤ) (u : D) (y : I) :
      action V B (fun j i => z j i * b) u y = action V B z u y * b := by
    simp only [action,Finset.sum_mul,mul_assoc]
  exact ⟨_,fun q y => by rw [eq,hz];simp,fun u y => by rw [eq,hf]⟩

omit [Fintype Q] in
theorem promote (A : Port V J Q (Unit ⊕ U))
    (h : ∀ f : I → ℤ, ∃ g, A.Hit 0 g ∧ ∀ i, g (.inl ()) i = f i) :
    ∃ B : Port V J (Q ⊕ Unit) U,
      ∀ g, A.Hit 0 g → (∀ i, g (.inl ()) i = 0) → B.Hit 0 (fun u => g (.inr u)) := by
  let D (j : J) := Sum.elim (A.main j) (fun _ : Unit => A.side j (.inl ()))
  have onto : ∀ t : Q ⊕ Unit → I → ℤ, ∃ z, ∀ q i, action V D z q i = t q i := by
    intro t
    obtain ⟨z,hz⟩ := A.onto (fun q => t (.inl q))
    obtain ⟨g,⟨w,hw,hg⟩,e⟩ := h (fun i => t (.inr ()) i - action V A.side z (.inl ()) i)
    have lin {D : Type} (B : J → D → I → ℤ) (u : D) (y : I) :
        action V B (z+w) u y = action V B z u y + action V B w u y := by
      simp only [action,Pi.add_apply,mul_add,sum_add_distrib]
    refine ⟨z+w,?_⟩
    rintro (q|⟨⟩) i
    · change action V A.main _ _ _ = _
      simp [lin,hz,hw]
    change action V A.side (z+w) (.inl ()) i = _
    rw [lin,hg,e]
    ring
  refine ⟨⟨D,fun j u => A.side j (.inr u),onto⟩,?_⟩
  rintro g ⟨z,hz,hg⟩ e
  refine ⟨z,?_,fun u => hg (.inr u)⟩
  rintro (q|⟨⟩) i
  · exact hz q i
  exact (hg (.inl ()) i).trans (e i)

end IntegralSlices.Circuit
