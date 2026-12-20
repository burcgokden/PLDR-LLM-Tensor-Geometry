module
public import SliceCore.Fourth.Stages
public import SliceCore.Fourth.Packing
/-! Sparse formula for the four additional outputs. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Circuit
open Finset Four

def pick (r : I → ℤ) (i : ℕ) := if h : i < 4 then r ⟨i,h⟩ else 0

def aRow (r : I → ℤ) (b : Bool) (i : I) := pick r (i.val+b.toNat)

theorem aRow_eq (r : I → ℤ) (b : Bool) (i : I) :
    (∑ x, r x * A b i x) = aRow r b i := by
  cases b
  · rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [A,shiftPair,aRow,pick,show i.val < 4 from i.isLt]
    intro j _ h
    simp [A,shiftPair,h]
  change (∑ x : Fin 4, r x * A true i x) = _
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [A,shiftPair,aRow,pick,Fin.ext_iff]

def kRow (r : I → ℤ) (c b : Bool) (j : I) :=
  let v := 3-c.toNat
  let y := j.val + (!b).toNat
  if y ≤ v then (if b then pick r (v-y) else -pick r (v-y)) else 0

set_option maxHeartbeats 650000 in
theorem kRow_eq (r : I → ℤ) (c b : Bool) (j : I) :
    (∑ x, r x * K c b x j) = kRow r c b j := by
  change (∑ x : Fin 4, r x * K c b x j) = _
  rw [Fin.sum_univ_four]
  cases c <;> cases b <;> fin_cases j <;> norm_num [K,kRow,pick]

def top (d : DOne) (u : Mid) (y : II) (c : Bool) :=
  kRow (fun x => aRow (d (u,x)) true y.1) c true y.2 +
  kRow (fun x => aRow (d (u,x)) false y.1) c false y.2

def coeffTimes (r z : ℤ) := if r = 0 then 0 else r*z
theorem times_eq (r z : ℤ) : coeffTimes r z = r*z := by unfold coeffTimes;split <;> simp_all

theorem square_eq (d : DOne) (a : Bool → ℤ) (u : Mid) (y : II) :
    square d a u y = coeffTimes (top d u y true) (a true) +
      coeffTimes (top d u y false) (a false) := by
  have e (c : Bool) : (∑ x, ∑ b, (∑ h, d (u,x) h * A b y.1 h) * K c b x y.2) = top d u y c := by
    rw [sum_comm,Fintype.sum_bool]
    simp only [aRow_eq,kRow_eq,top]
  simp only [square,Fintype.sum_bool,times_eq,← e]

theorem single_eq {U : Type} (d : U → I → ℤ) (a : Bool → ℤ) (u : U) (y : I) :
    single d a u y = coeffTimes (aRow (d u) true y) (a true) +
      coeffTimes (aRow (d u) false y) (a false) := by
  simp only [single,Fintype.sum_bool,times_eq,aRow_eq]

def symcode : Sym2 I → ℕ := Sym2.lift ⟨fun x y =>
    let k := min x.val y.val
    k * 4 + max x.val y.val - k*(k+1)/2 - 1, by
    intro x y
    simp only [min_comm x.val y.val,max_comm x.val y.val]⟩

def cell (x y : I) :=
  let k := min x.val y.val
  k * 4 + max x.val y.val - k*(k+1)/2 - 1

def valid (x y : I) := x.val + y.val != 0

theorem take (f : ℕ → ℤ) (x y : I) :
    ∑ o : O, f (symcode o.val) * V o x y =
      if valid x y then f (cell x y) else 0 := by
  by_cases e : s(x,y) = s((0:I),0)
  · have h := Sym2.eq_iff.mp e
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      rw [sum_eq_zero]
      · rfl
      intro o _
      simp [V,block,show s((0:I),0) ≠ o.val from fun he => o.property ⟨rfl,he.symm⟩]
  have ne : valid x y = true := by
    simp only [valid,bne_iff_ne]
    intro h
    exact e (by rw [show x=0 from Fin.ext (by simp;omega),show y=0 from Fin.ext (by simp;omega)])
  let r : O := ⟨s(x,y),fun h => e h.2⟩
  rw [sum_eq_single_of_mem r (mem_univ r),ite_eq_left ne]
  · simp [V,r,block,symcode,cell]
  intro o _ h
  simp [V,block,show s(x,y) ≠ o.val from fun he => h (Subtype.ext he.symm)]

theorem takeTwo (f : ℕ → ℕ → ℤ) (x y : II) :
    ∑ o : OO, f (symcode o.1.val) (symcode o.2.val) * VV o x y =
      if valid x.1 y.1 && valid x.2 y.2 then f (cell x.1 y.1) (cell x.2 y.2) else 0 := by
  rw [Fintype.sum_prod_type]
  have e (o : O) :
      ∑ p : O, f (symcode o.val) (symcode p.val) * VV (o,p) x y =
      (if valid x.2 y.2 then f (symcode o.val) (cell x.2 y.2) else 0) * V o x.1 y.1 := by
    rw [← take (f (symcode o.val)),sum_mul]
    apply sum_congr rfl
    intro p _
    unfold VV joined
    ring
  simp only [e]
  cases e₂ : valid x.2 y.2 <;> simp
  exact take (fun i => f i (cell x.2 y.2)) x.1 y.1

def firstIndex (i j : ℕ) (b : Bool) := 936 + b.toNat*81 + i*9 + j
def secondIndex (i j : ℕ) (y : I) (b : Bool) := y.val*234 + b.toNat*81 + i*9 + j
def thirdIndex (y : II) (i : ℕ) (b : Bool) :=
  y.1.val*234 + 162 + y.2.val*18 + b.toNat*9 + i

def firstVar (t : ℕ → ℤ) : First :=
  fun p b => t (firstIndex (symcode p.1.val) (symcode p.2.val) b)
def secondVar (t : ℕ → ℤ) : Second :=
  fun p y b => t (secondIndex (symcode p.1.val) (symcode p.2.val) y b)
def thirdVar (t : ℕ → ℤ) : Third := fun y p b => t (thirdIndex y (symcode p.val) b)

def sum4 (f : I → ℤ) := f 0 + f 1 + f 2 + f 3
theorem sum4_eq (f : I → ℤ) : sum4 f = ∑ i, f i := (Fin.sum_univ_four f).symm

def inner (d : DOne) (e : DTwo) (u : Mid) (y : II) (i j : ℕ) (t : ℕ → ℤ) :=
  coeffTimes (top d u y true) (t (firstIndex i j true)) +
  coeffTimes (top d u y false) (t (firstIndex i j false)) +
  (coeffTimes (aRow (e u) true y.2) (t (secondIndex i j y.1 true)) +
  coeffTimes (aRow (e u) false y.2) (t (secondIndex i j y.1 false)))

def outer (k : DThree) (u : II) (y : II) (r : I) (i : ℕ) (t : ℕ → ℤ) :=
  coeffTimes (aRow (k u) true r) (t (thirdIndex y i true)) +
  coeffTimes (aRow (k u) false r) (t (thirdIndex y i false))

def entry (d : DOne) (e : DTwo) (k : DThree) (u : I) (y : Quad) (t : ℕ → ℤ) :=
  sum4 (fun x => sum4 fun z =>
    if valid x y.2.1 && valid z y.2.2 then
      inner d e (u,x,z) y.1 (cell x y.2.1) (cell z y.2.2) t else 0) +
  sum4 (fun z => if valid z y.2.2 then outer k (u,z) y.1 y.2.1 (cell z y.2.2) t else 0)

theorem entry_eq (d : DOne) (e : DTwo) (k : DThree) (u : I) (y : Quad) (t : ℕ → ℤ) :
    residual d e k (firstVar t) (secondVar t) (thirdVar t) u y = entry d e k u y t := by
  unfold residual entry contracted lastOutput
  simp only [contracted,sum4_eq]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro z _
    have h := takeTwo (fun i j => inner d e (u,x,z) y.1 i j t) (x,z) y.2
    simpa only [firstOutput,firstVar,secondVar,single_eq,square_eq,inner] using h
  apply sum_congr rfl
  intro z _
  have h := take (fun i => outer k (u,z) y.1 y.2.1 i t) z y.2.2
  simpa only [thirdVar,single_eq,outer] using h

theorem entry_bound (d : DOne) (e : DTwo) (k : DThree)
    (hd : ∀ u i, |d u i| ≤ 1) (he : ∀ u i, |e u i| ≤ 1) (hk : ∀ u i, |k u i| ≤ 1)
    (u : I) (y : Quad) : LinearBound 104 (entry d e k u y) := by
  have h1 {r : I → ℤ} (hr : ∀ i, |r i| ≤ 1) (b : Bool) (x : I) : |aRow r b x| ≤ 1 := by
    unfold aRow pick
    split
    · exact hr _
    simp
  have h2 (r : I → ℤ) (hr : ∀ i, |r i| ≤ 1) (c b : Bool) (x : I) : |kRow r c b x| ≤ 1 := by
    unfold kRow pick
    dsimp
    split
    · split <;> split <;> simp [hr]
    simp
  have h3 (u : Mid) (b : Bool) : |top d u y.1 b| ≤ 2 := by
    unfold top
    exact (abs_add_le _ _).trans (add_le_add (h2 _ (fun _ => h1 (hd _) _ _) _ _ _)
      (h2 _ (fun _ => h1 (hd _) _ _) _ _ _))
  have z (n : ℕ) : LinearBound n (fun _ => 0) :=
    ⟨by simp,fun _ _ => by simp⟩
  have s {n : ℕ} {f : I → (ℕ → ℤ) → ℤ} (h : ∀ i, LinearBound n (f i)) :
      LinearBound (4*n) (fun x => sum4 (fun i => f i x)) := by
    simp only [sum4_eq]
    exact LinearBound.sum h
  unfold entry
  apply LinearBound.add (b:=4*(4*6)) (c:=4*2)
  · apply s
    intro x
    apply s
    intro w
    split
    · simp only [inner,times_eq]
      exact LinearBound.add
        (LinearBound.add ((LinearBound.get _).scale (c:=2) (h3 _ _))
          ((LinearBound.get _).scale (c:=2) (h3 _ _)))
        (LinearBound.add ((LinearBound.get _).scale (c:=1) (h1 (he _) _ _))
          ((LinearBound.get _).scale (c:=1) (h1 (he _) _ _)))
    exact z _
  apply s
  intro w
  split
  · simp only [outer,times_eq]
    exact LinearBound.add ((LinearBound.get _).scale (c:=1) (h1 (hk _) _ _))
      ((LinearBound.get _).scale (c:=1) (h1 (hk _) _ _))
  exact z _

def pos (u : I) (y : Quad) := y.1.1.val*256 + u.val*64 + y.1.2.val*16 +
  y.2.1.val*4 + y.2.2.val
def at4 (i : ℕ) : I := ⟨i%4,Nat.mod_lt _ (by decide)⟩
def back (i : ℕ) : I × Quad :=
  (at4 (i/64), (at4 (i/256),at4 (i/16)), at4 (i/4), at4 i)
theorem pos_lt (u : I) (y : Quad) : pos u y < 1024 := by
  unfold pos
  omega
theorem back_pos (u : I) (y : Quad) : back (pos u y) = (u,y) := by
  rcases y with ⟨⟨a,b⟩,c,d⟩
  simp only [back,pos,at4,Prod.mk.injEq,Fin.ext_iff]
  omega

def mask (v : ℕ → ℕ) (j : ℕ) := v j &&& lanes 8191
theorem masked (v : ℕ → ℕ) (j : ℕ) : safe (mask v j) := by
  unfold safe mask
  rw [Nat.and_assoc,Nat.and_self]

theorem four_of_certificate (d : DOne) (e : DTwo) (k : DThree)
    (hd : ∀ u i, |d u i| ≤ 1) (he : ∀ u i, |e u i| ≤ 1) (hk : ∀ u i, |k u i| ≤ 1)
    (v : ℕ → ℕ)
    (data : ∀ u y, entry d e k u y (fun j => signed (mask v j)) = (radix:ℤ)^pos u y) :
    Realizes 2 true 4 10 := by
  apply complete d e k
  intro f
  let t (i j : ℕ) := unpack (mask v j) i
  let w (i : ℕ) := f (back i).1 (back i).2
  let a (j : ℕ) := ∑ i ∈ range 1024, t i j * w i
  refine ⟨firstVar a,secondVar a,thirdVar a,?_⟩
  funext u y
  have h := entry_bound d e k hd he hk u y
  rw [entry_eq]
  unfold a
  rw [h.1 t 1024 w, sum_eq_single_of_mem (pos u y) (mem_range.mpr (pos_lt u y))]
  · have hh := h.decode (by decide) _ (masked v) _ (pos_lt u y) (data u y) _ (pos_lt u y)
    change entry d e k u y (t (pos u y)) = _ at hh
    rw [hh,ite_eq_left rfl,one_mul]
    simp [w,back_pos]
  intro i hi ne
  have hh := h.decode (by decide) _ (masked v) _ (pos_lt u y) (data u y) _ (mem_range.mp hi)
  change entry d e k u y (t i) = _ at hh
  rw [hh,ite_eq_right ne,zero_mul]


end IntegralSlices.Circuit
