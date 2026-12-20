module
public import RealCore.RationalBlocks
public import RealCore.Binary.Computation
/-! Packed binary certificates for the centered fourth power.
A single word holds 2048 binary entries of the inverse. The row checker
uses eight lanes for the final three bits of an output coordinate. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Binary
set_option exponentiation.threshold 2053
open Matrix Finset RestrictedImage

theorem xor_bit (x y j : ℕ) :
    bit (Nat.xor x y) j = bit x j + bit y j := by
  unfold bit
  change (((x ^^^ y).testBit j).toNat : F) = _
  rw [Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide +kernel

@[simp] theorem bit_zero (i : ℕ) : bit 0 i = 0 := by simp [bit]

theorem pack_step (f : ℕ → ℕ) (k : ℕ) :
    pack f (k+1) = 2^(2048*k) * f k + pack f k := by
  change (f k <<< (2048*k)) + pack f k = _
  rw [Nat.shiftLeft_eq,Nat.mul_comm (f k)]

theorem pack_lt {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2^2048) :
    pack f n < 2^(2048*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have a := ih (fun i h => hf i (by omega))
    rw [pack_step, Nat.mul_succ, pow_add]
    calc
      _ < 2^(2048*n) * f n + 2^(2048*n) := Nat.add_lt_add_left a _
      _ = 2^(2048*n) * (f n + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (hf _ (by omega))

theorem pack_bit {f : ℕ → ℕ} {n k j : ℕ} (hf : ∀ i < n, f i < 2^2048)
    (hk : k < n) (hj : j < 2048) :
    bit (pack f n) (2048*k+j) = bit (f k) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ha : ∀ i < n, f i < 2^2048 := fun i e => hf i (by omega)
    rw [pack_step, bit, Nat.testBit_two_pow_mul_add _ (pack_lt ha)]
    by_cases he : k < n
    · rw [ite_eq_left (by omega)]
      exact ih ha he
    have : k = n := by omega
    subst k
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rfl

theorem pack_mul (v n : ℕ) (f : ℕ → ℕ) :
    v * pack f n = pack (fun i => v * f i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack_step,pack_step,mul_add,ih]; ring

theorem spread_bit {v i : ℕ} (hv : v < 2^2048) (hi : i < 2048)
    (m : ℕ) (k : Fin 8) :
    bit (v * spread m) (2048*k.val+i) = bit m k.val * bit v i := by
  rw [spread, pack_mul,pack_bit _ k.isLt hi]
  · unfold bit
    cases m.testBit k.val <;> simp
  intro j _
  cases m.testBit j <;> simp only [Bool.toNat_false,Bool.toNat_true,mul_zero,mul_one]
  · positivity
  exact hv

theorem target_bit {y y' : ℕ} (hy : y < 256) (hy' : y' < 256) (k u : Fin 8) :
    bit (target y) (2048*k.val+(8*y'+u.val)) =
      if y=y' ∧ k=u then 1 else 0 := by
  have h (i : ℕ) (hi : i < 8) : Nat.shiftLeft 1 (8*y+i) < 2^2048 := by
    change (1 <<< (8*y+i)) < _
    rw [Nat.shiftLeft_eq,one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [target,pack_bit h k.isLt (by omega),bit]
  change (((1 <<< (8*y+k.val)).testBit (8*y'+u.val)).toNat : F) = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  split
  · rename_i h'; rw [decide_eq_true (by omega)]; simp
  · rename_i h'; rw [decide_eq_false (by omega)]; simp


def out (a g i : ℕ) : F := if tag a = g then bit (read a) i else 0

def value (v : ℕ → ℕ) (y g i : ℕ) (k : Fin 8) (e : Entry) : F :=
  bit e.2.2 k.val * out (cell v y e) g i

theorem group_spec (v : ℕ → ℕ) (y g i : ℕ) (k : Fin 8) (hi : i < 2048)
    (es : List Entry) (h : (group v y g es).2 = true) (g' : ℕ) :
    (es.map (value v y g' i k)).sum =
      if g = g' then bit (group v y g es).1 (2048*k.val+i) else 0 := by
  induction es with
  | nil => simp [group]
  | cons e es ih =>
    simp only [group,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    obtain ⟨⟨hb,ha⟩,ht⟩ := h
    rw [List.map_cons,List.sum_cons,ih ht]
    have bound : read (cell v y e) < 2^2048 := by omega
    simp only [value, out, group, xor_bit, spread_bit bound hi]
    rcases ha with h'|h'
    · rw [h']; split <;> simp
    · rw [h']
      simp [read]

theorem grade_inj (a b y : ℕ) (h : grade a y = grade b y) : a = b := by
  change a ^^^ color y = b ^^^ color y at h
  simpa using congrArg (fun i => i ^^^ color y) h

theorem check_eq {v : ℕ → ℕ} {t : ℕ} {es : List Entry} (ok : checked v t es = true)
    {y y' : ℕ} (hy : y < 256) (hy' : y' < 256) (t' : ℕ) (k u : Fin 8) :
    (es.map (value v y (grade t' y') (8*y'+u.val) k)).sum =
        if t=t' ∧ k=u ∧ y=y' then 1 else 0 := by
  have h := List.all_eq_true.mp ok y (List.mem_range.mpr hy)
  simp only [valid,Bool.and_eq_true,Nat.beq_eq] at h
  rw [group_spec v y (grade t y) (8*y'+u.val) k (by omega) es h.1,h.2,target_bit hy hy']
  by_cases he : y = y'
  · subst y'
    have hgt : grade t y = grade t' y ↔ t = t' := ⟨grade_inj _ _ _,by rintro rfl; rfl⟩
    by_cases h : t=t' <;> simp [hgt,h]
  simp [he]


abbrev W := Word 2 4
abbrev B := Box 2 true 4
abbrev Letter := Index 2

def num (x : W) : ℕ := 64*(x 0).val + 16*(x 1).val + 4*(x 2).val + (x 3).val

theorem num_lt (x : W) : num x < 256 := by
  have h (i : Fin 4) : (x i).val < 4 := (x i).isLt
  unfold num
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

def dec (a : ℕ) : W := ![⟨a/64%4,by omega⟩, ⟨a/16%4,by omega⟩,
    ⟨a/4%4,by omega⟩,⟨a%4,by omega⟩]

theorem num_dec {a : ℕ} (ha : a < 256) : num (dec a) = a := by
  simp [num,dec]
  omega

theorem num_inj : Function.Injective num := by
  intro x y e
  have h (x : W) (i : Fin 4) : (x i).val < 4 := (x i).isLt
  have := h x 0
  have := h x 1
  have := h x 2
  have := h x 3
  have := h y 0
  have := h y 1
  have := h y 2
  have := h y 3
  unfold num at e
  funext i
  apply Fin.ext
  fin_cases i <;> simp <;> omega

theorem parts (x : W) :
    num x / 16 = 4*(x 0).val+(x 1).val ∧ num x % 16 = 4*(x 2).val+(x 3).val := by
  have h (i : Fin 4) : (x i).val < 4 := (x i).isLt
  unfold num
  have := h 2
  have := h 3
  omega

def digit (x y : Fin 4) : ℕ := 4*x.val+y.val
theorem pair_sym : ∀ a b x y : Fin 4,
    code (digit a b) (digit x y) = code (digit x b) (digit a y) ∧
    code (digit a b) (digit x y) = code (digit a y) (digit x b) := by
  decide +kernel

theorem code_sym (a b x y a' b' x' y' : Letter)
    (ha : s(a,x) = s(a',x')) (hb : s(b,y) = s(b',y')) :
    code (digit a b) (digit x y) = code (digit a' b') (digit x' y') := by
  rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact (pair_sym _ _ _ _).2
  · exact (pair_sym _ _ _ _).1
  · exact (pair_sym _ _ _ _).1.trans (pair_sym _ _ _ _).2

theorem corner : ∀ a b x y : Fin 4,
    ((a.val=0 ∧ x.val=0) ∨ (b.val=0 ∧ y.val=0)) →
      code (digit a b) (digit x y) = 128 := by
  decide +kernel

theorem invalid (x y : W) (h : ∃ i, (x i).val = 0 ∧ (y i).val = 0) (v : ℕ → ℕ) (j : ℕ) :
    get v j (num x) (num y) = 0 := by
  have hp (a b d e : Fin 4) : code (digit a b) (digit d e) ≤ 255 := by
    unfold code
    exact Nat.and_le_left
  have stop : ∀ n : Fin 256, Nat.ble (Nat.lor 128 n.val) 127 = false ∧
      Nat.ble (Nat.lor n.val 128) 127 = false := by decide +kernel
  rw [get,(parts x).1,(parts y).1,(parts x).2,(parts y).2]
  let lo := code (digit (x 2) (x 3)) (digit (y 2) (y 3))
  let hi := code (digit (x 0) (x 1)) (digit (y 0) (y 1))
  have eq : Nat.ble (Nat.lor hi lo) 127 = false := by
    have e : hi = 128 ∨ lo = 128 := by
      obtain ⟨i,hi⟩ := h
      fin_cases i
      · exact .inl (corner _ _ _ _ (.inl hi))
      · exact .inl (corner _ _ _ _ (.inr hi))
      · exact .inr (corner _ _ _ _ (.inl hi))
      · exact .inr (corner _ _ _ _ (.inr hi))
    rcases e with e | e
    · rw [e]; exact (stop ⟨lo, Nat.lt_succ_of_le (hp _ _ _ _)⟩).1
    rw [e]; exact (stop ⟨hi, Nat.lt_succ_of_le (hp _ _ _ _)⟩).2
  exact show cond (Nat.ble (Nat.lor hi lo) 127) _ _ = _ by rw [eq]; rfl


theorem get_symm (v : ℕ → ℕ) (j : ℕ) (x y x' y' : W)
    (e : ∀ i, s(x i,y i) = s(x' i,y' i)) :
    get v j (num x) (num y) = get v j (num x') (num y') := by
  simp only [get,(parts x).1,(parts x).2,(parts y).1,(parts y).2,
    (parts x').1,(parts x').2,(parts y').1,(parts y').2]
  have h (a b : Fin 4) :
      code (4*(x a).val+(x b).val) (4*(y a).val+(y b).val) =
      code (4*(x' a).val+(x' b).val) (4*(y' a).val+(y' b).val) :=
    code_sym _ _ _ _ _ _ _ _ (e a) (e b)
  rw [h 0 1,h 2 3]

theorem realize (v : ℕ → ℕ) (j g i : ℕ) :
    ∃ z : B → F, ∀ x y : W,
      (∑ b : B, (words (block 2 true) 4 b x y : F) * z b) =
        out (get v j (num x) (num y)) g i := by
  classical
  let eq (b : B) (x y : W) := ∀ r, s(x r,y r) = (b r).val
  have chooseValue (b : B) : ∃ z, ∀ x y, eq b x y →
      z = out (get v j (num x) (num y)) g i := by
    by_cases a : ∃ x y, eq b x y
    · obtain ⟨x,y,ha⟩ := a
      refine ⟨out (get v j (num x) (num y)) g i, fun u w h => ?_⟩
      rw [get_symm v j x y u w (fun r => (ha r).trans (h r).symm)]
    exact ⟨0,fun x y h => (a ⟨x,y,h⟩).elim⟩
  choose z hz using chooseValue
  refine ⟨z,fun x y => ?_⟩
  have zero (b : B) (ne : ¬eq b x y) : words (block 2 true) 4 b x y = 0 := by
    obtain ⟨r,hr⟩ := not_forall.mp ne
    exact Finset.prod_eq_zero (mem_univ r) (by simp [block,hr])
  by_cases a : ∃ r, (x r).val = 0 ∧ (y r).val = 0
  · rw [invalid x y a]
    have o : out 0 g i = 0 := by simp [out,read]
    rw [o]
    obtain ⟨r,hx,hy⟩ := a
    apply Finset.sum_eq_zero
    intro b _
    rw [zero b,Int.cast_zero,zero_mul]
    intro h
    apply (b r).property
    exact ⟨rfl,(h r).symm.trans (by rw [show x r = 0 from Fin.ext hx,show y r = 0 from Fin.ext hy])⟩
  let b : B := fun r => ⟨s(x r,y r),by
    rintro ⟨_,he⟩
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩|⟨hx,hy⟩ <;> exact a ⟨r,by rw [hx];rfl,by rw [hy];rfl⟩⟩
  rw [sum_eq_single b]
  · have hv : words (block 2 true) 4 b x y = 1 := Finset.prod_eq_one fun r _ =>
      by simp [block,b]
    rw [hv,Int.cast_one,one_mul]
    exact hz b x y (fun _ => rfl)
  · intro d _ hd
    rw [zero d (fun he => hd (funext fun r => Subtype.ext (he r).symm)),Int.cast_zero,zero_mul]
  · simp

abbrev Row := Fin 32 × Fin 8

def lab (e : Entry) : Fin 10 := ⟨e.1%10, by omega⟩
def point (e : Entry) : W := dec (e.2.1%256)

def coeff (k : Fin 8) (es : List Entry) (j : Fin 10) (x : W) : ℤ :=
  (es.map (fun e => if j=lab e ∧ x=point e then
    ((e.2.2.testBit k.val).toNat : ℤ) else 0)).sum

theorem contract (v : ℕ → ℕ) (k : Fin 8) (es : List Entry) (y : W) (g i : ℕ) :
    (∑ j : Fin 10, ∑ x : W, (coeff k es j x : F) * out (get v j.val (num x) (num y)) g i) =
      (es.map (value v (num y) g i k)).sum := by
  induction es with
  | nil => simp [coeff]
  | cons e es ih =>
    have h (j : Fin 10) (x : W) : coeff k (e::es) j x =
        (if j=lab e ∧ x=point e then ((e.2.2.testBit k.val).toNat : ℤ) else 0) +
        coeff k es j x := by simp [coeff]
    simp only [h,Int.cast_add,add_mul,Finset.sum_add_distrib,List.map_cons,List.sum_cons,ih]
    apply congrArg (fun z : F => z + (es.map (value v (num y) g i k)).sum)
    have hp : num (point e) = e.2.1%256 := num_dec (by omega)
    rw [Finset.sum_eq_single (lab e)]
    · rw [Finset.sum_eq_single (point e)]
      · simp [hp,value,cell,lab,bit]
      · intro x _ hne; simp [hne]
      · simp
    · intro x _ hne; simp [hne]
    · simp

theorem onto_mod_two (v : ℕ → ℕ) (rs : Fin 32 → List Entry)
    (ok : ∀ t : Fin 32, checked v t.val (rs t) = true) :
    ∃ A : Fin 10 → W → W → ℤ, Pencil.good 2 (system (words (block 2 true) 4) A) := by
  classical
  let e : W ≃ Row := Fintype.equivOfCardEq (by simp [W,Word,Index,Row])
  let A (j : Fin 10) (r x : W) := coeff (e r).2 (rs (e r).1) j x
  let g (r y : W) := grade (e r).1.val (num y)
  let i (r y : W) := 8*num y+(e r).2.val
  choose z hz using fun (j : Fin 10) (r y : W) => realize v j.val (g r y) (i r y)
  let Y : Matrix (Fin 10 × B) (W × W) F := Matrix.of fun b a => z b.1 a.1 a.2 b.2
  refine ⟨A,Y,?_⟩
  ext ⟨r,y⟩ ⟨s,w⟩
  have id : ((e r).1.val=(e s).1.val ∧ (e r).2=(e s).2 ∧ num y=num w) ↔ (r,y)=(s,w) := by
    simp only [Fin.val_inj,num_inj.eq_iff,Prod.mk.injEq,← and_assoc,
      ← Prod.ext_iff,e.injective.eq_iff]
  simp only [Matrix.one_apply,← id]
  rw [← check_eq (ok (e r).1) (num_lt y) (num_lt w) (e s).1.val]
  rw [← contract v (e r).2 (rs (e r).1) y (g s w) (i s w)]
  simp only [Matrix.mul_apply,Pencil.reduce,Matrix.map_apply,Int.coe_castRingHom,
    system,Matrix.of_apply,Fintype.sum_prod_type,Int.cast_sum,Int.cast_mul,Y,A]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← hz j s w x y,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem rational (v : ℕ → ℕ) (rs : Fin 32 → List Entry)
    (ok : ∀ t : Fin 32, checked v t.val (rs t) = true) :
    RationalBlocks.Reaches (words (block 2 true) 4) (Fin 10) W := by
  obtain ⟨A,Y,hY⟩ := onto_mod_two v rs ok
  let D := system (words (block 2 true) 4) A
  let U : Matrix (Fin 10 × B) (W × W) ℤ := Matrix.of fun i j => (Y i j).val
  have hu : U.map (Int.castRingHom (ZMod 2)) = Y := by ext i j; simp [U]
  have unit : ((D * U).det : ZMod 2) = 1 := by
    change Int.castRingHom (ZMod 2) (D * U).det = 1
    rw [RingHom.map_det]
    change ((D * U).map (Int.castRingHom (ZMod 2))).det = 1
    change D.map (Int.castRingHom (ZMod 2)) * Y = 1 at hY
    rw [Matrix.map_mul,hu,hY,Matrix.det_one]
  apply RationalBlocks.from_minor A U
  change (D * U).det ≠ 0
  intro h
  rw [h, Int.cast_zero] at unit
  exact zero_ne_one unit

end IntegralSlices.Binary
