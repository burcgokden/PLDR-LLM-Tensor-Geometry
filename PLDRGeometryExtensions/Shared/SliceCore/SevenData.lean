module
public import SliceCore.Seven
@[expose] public section
noncomputable section
namespace IntegralSlices.Seven
open Matrix Finset IntegralSlices.Path

namespace W16
abbrev I := Index 14
abbrev Q := Outputs 7

/-- Vertices, edges, and the terminal letter, in that order. -/
def letter : Letters 7 ≃ I where
  toFun
    | none => 15
    | some (.inl i) => ⟨i.val,by omega⟩
    | some (.inr a) => ⟨a.val+8,by omega⟩
  invFun := ![some (.inl 0),some (.inl 1),some (.inl 2),some (.inl 3),some (.inl 4),some (.inl 5),some (.inl 6),some (.inl 7),some (.inr 0),some (.inr 1),some (.inr 2),some (.inr 3),some (.inr 4),some (.inr 5),some (.inr 6),none]
  left_inv := by
    rintro (_|i|a)
    · rfl
    · fin_cases i <;> rfl
    · fin_cases a <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The three symmetric matrices of each kernel vector. Each entry uses
three bits with bias three. The low bits are the first entry of row zero. -/
def data : ℕ → ℕ → ℕ
  | 0, 0 => 0x6e45126db6db7228936db6db91449b6db6db8a24db6db6db5126db6db6db8936db6db6db49b6db6db6db4db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6d16db6db6db68b6db6db6db45b6db6db6da2db6db6db6d16dd6db6db68b6ec
  | 0, 1 => 0x6db6db68b6ec6db6db45b7636db6da2dbb1b6db6d16dd8db6db68b6ec6db6db45b7636db6da2dbb1b6db6d16dd8db6db68b6ec6db6db45b7636db6db2dbb1b6db6db6dd8db6db6db6ec6db6db6db7636db6db6dbb1b6db6db6db8db6db6db6db
  | 0, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6e56db6db6db72b6db6db6db95b6db6db6dcadb6db6db6e56d96db6db72b6ca6db6db95b6536db6dcadb29b6db6e56d94db6db72b6ca6db6db95b6536db6dcadb29b6db6e56d94db6db
  | 1, 0 => 0x7144db6db6db8a26db6db6db5136db6db6db89b6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6d36db6db6db69b6db6db6db4db6db6db6da6dc6db6db6d36e36db6db69b71b6db6db4db8db
  | 1, 1 => 0x6db6db4db8db6db6da6dc6db6db6d36e36db6db69b71b6db6db4db8db6db6da6dc6db6db6d36e36db6db69b71b6db6db4db8db6db6db6dc6db6db6db6e36db6db6db71b6db6db6db8db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db
  | 1, 2 => 0x6db6db6db6db6db6db6db6dc6db6db6db6e36db6db6db71b6db6db6db8db6db6db6dc6da6db6db6e36d36db6db71b69b6db6db8db4db6db6dc6da6db6db6e36d36db6db71b69b6db6db8db4db6db6dc6da6db6db6e36d36db6db71b69b6db6db
  | 2, 0 => 0x6da8a36db6db6d451b6db6db6a28db6db6db5146db6db6db8a36db6db6db51b6db6db6db8db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6e36db6db6db71b6db6db6db8db6db6db6dc6da6db6db6e36d3
  | 2, 1 => 0x6db6db6e36d36db6db71b69b6db6db8db4db6db6dc6da6db6db6e36d36db6db71b69b6db6db8db4db6db6dc6da6db6db6e36d36db6db71b69b6db6db8db4db6db6db6da6db6db6db6d36db6db6db69b6db6db6db4db6db6db6db6db6db6db6db
  | 2, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6d36db6db6db69b6db6db6db4db6db6db6da6dc6db6db6d36e36db6db69b71b6db6db4db8db6db6da6dc6db6db6d36e36db6db69b71b6db6db4db8db6db6da6dc6db6db
  | 3, 0 => 0x6e534b6db6db729a5b6db6db94d2db6db6dba696db6db6db34b6db6db6dba5b6db6db6db2db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6d06db6db6db6836db6db6db41b6db6db6da0db6db6db6d06dd6db6db6836eb
  | 3, 1 => 0x6db6db6836eb6db6db41b75b6db6da0dbadb6db6d06dd6db6db6836eb6db6db41b75b6db6da0dbadb6db6d06dd6db6db6836eb6db6db41b75b6db6db0dbadb6db6db6dd6db6db6db6eb6db6db6db75b6db6db6dbadb6db6db6db6db6db6db6db
  | 3, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6e66db6db6db7336db6db6db99b6db6db6dccdb6db6db6e66d96db6db7336cb6db6db99b65b6db6dccdb2db6db6e66d96db6db7336cb6db6db99b65b6db6dccdb2db6db6e66d96db6db
  | 4, 0 => 0x6e289b6db6db7144db6db6db8a26db6db6db5136db6db6db89b6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6d36db6db6db69b6db6db6db4db6db6db6da6dc6db6db6d36e36db6db69b71b
  | 4, 1 => 0x6db6db69b71b6db6db4db8db6db6da6dc6db6db6d36e36db6db69b71b6db6db4db8db6db6da6dc6db6db6d36e36db6db69b71b6db6db4db8db6db6db6dc6db6db6db6e36db6db6db71b6db6db6db8db6db6db6db6db6db6db6db6db6db6db6db
  | 4, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6e36db6db6db71b6db6db6db8db6db6db6dc6da6db6db6e36d36db6db71b69b6db6db8db4db6db6dc6da6db6db6e36d36db6db71b69b6db6db8db4db6db6dc6da6db6db6e36d36db6db
  | 5, 0 => 0x71d34b6db6db8e9a5b6db6db74d2db6db6dba696db6db6db34b6db6db6dba5b6db6db6db2db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6d26db6db6db6916db6db6db48b6db6db6da45b6db6db6d22db6db6db6916dd6db6db48b6eb
  | 5, 1 => 0x6db6db48b6eb6db6da45b75b6db6d22dbadb6db6916dd6db6db48b6eb6db6da45b75b6db6d22dbadb6db6916dd6db6db48b6eb6db6db45b75b6db6db2dbadb6db6db6dd6db6db6db6eb6db6db6db75b6db6db6dbadb6db6db6db6db6db6db6db
  | 5, 2 => 0x6db6db6db6db6db6db6db6dc6db6db6db6e46db6db6db7256db6db6db92b6db6db6dc95b6db6db6e4adb6db6db7256d96db6db92b6cb6db6dc95b65b6db6e4adb2db6db7256d96db6db92b6cb6db6dc95b65b6db6e4adb2db6db7256d96db6db
  | 6, 0 => 0x6d26dd6db6db6936eb6db6db49b75b6db6db4dbadb6db6db6dd6db6db6db6eb6db6db6db75b6db6db6dbadb6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6e56db6db6db72c6db6db6db9636db6db6dcb1b6db6db6e58d96db6db72c6c9
  | 6, 1 => 0x6db6db72c6c96db6db96364b6db6dcb1b25b6db6e58d92db6db72c6c96db6db96364b6db6dcb1b25b6db6e58d92db6db72c6c96db6db96364b6db6dbb1b25b6db6db8d92db6db6db6c96db6db6db64b6db6db6db25b6db6db6db2db6db6db6db
  | 6, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6d16db6db6db68a6db6db6db4536db6db6da29b6db6db6d14dd6db6db68a6ed6db6db45376b6db6da29bb5b6db6d14ddadb6db68a6ed6db6db45376b6db6da29bb5b6db6d14ddadb6db
  | _, _ => 0

def K (i : Fin 7) : Fam 14 := fun j => Matrix.of fun x y =>
  let z := (data i.val j.val) >>> (3*(x.val*16+y.val))
  ((z%8 : ℕ) : ℤ)-3

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def entry (A : Matrix I I ℤ) (x y : I) : ℤ := A x y

theorem symmetric : ∀ i j (x y : I), entry (K i j) x y = entry (K i j) y x := by decide +kernel

theorem null : ∀ (i : Fin 7) (u : Q) (y : I),
    ∑ j, ∑ x, terminal letter j u x * K i j x y = 0 := by
  decide +kernel

def P := shear 14 4 9
def which (b : Bool) : I := if b then 3 else 1

theorem invert : P * P = 1 := by
  ext i j
  exact (by decide +kernel : ∀ x y : I, entry (P*P) x y = entry 1 x y) i j

theorem coordinates : ∀ i j, read which (change P (K i)) j =
    if i=j then 1 else 0 := by decide +kernel

theorem seven : Rect (block 14 true) 7 59 := by
  have h := Seven.extend _ _ (prescribe letter P invert which K symmetric null coordinates)
  simpa [Outputs,Vertex,Nat.mul_comm] using h

end W16

namespace W18
abbrev I := Index 16
abbrev Q := Outputs 8

/-- Vertices, edges, and the terminal letter, in that order. -/
def letter : Letters 8 ≃ I where
  toFun
    | none => 17
    | some (.inl i) => ⟨i.val,by omega⟩
    | some (.inr a) => ⟨a.val+9,by omega⟩
  invFun := ![some (.inl 0),some (.inl 1),some (.inl 2),some (.inl 3),some (.inl 4),some (.inl 5),some (.inl 6),some (.inl 7),some (.inl 8),some (.inr 0),some (.inr 1),some (.inr 2),some (.inr 3),some (.inr 4),some (.inr 5),some (.inr 6),some (.inr 7),none]
  left_inv := by
    rintro (_|i|a)
    · rfl
    · fin_cases i <;> rfl
    · fin_cases a <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The three symmetric matrices of each kernel vector. Each entry uses
three bits with bias three. The low bits are the first entry of row zero. -/
def data : ℕ → ℕ → ℕ
  | 0, 0 => 0x4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db
  | 0, 1 => 0x6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db
  | 0, 2 => 0x6db6db6db6db6db6db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db
  | 1, 0 => 0x6db8a26db6db6db7144db6db6db6e289b6db6db6dc5136db6db6db8a26db6db6db6d44db6db6db6db89b6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b71b6db6db6d36e3
  | 1, 1 => 0x6db6db6db4db8db6db6db69b71b6db6db6d36e36db6db6da6dc6db6db6db4db8db6db6db69b71b6db6db6d36e36db6db6da6dc6db6db6db4db8db6db6db69b71b6db6db6d36e36db6db6da6dc6db6db6db4db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db6db6db6db6db6db
  | 1, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b69b6db6db6e36d36db6db6dc6da6db6db6db8db4db6db6db71b69b6db6db6e36d36db6db6dc6da6db6db6db8db4db6db6db71b69b6db6db6e36d36db6db
  | 2, 0 => 0x6a28a28db6db6d451451b6db6db8a28a36db6db6d45146db6db6db8a28db6db6db6d451b6db6db6db8a36db6db6db6d46db6db6db6db8db6db6db6db6db6db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6da
  | 2, 1 => 0x6db6db71b6db69b6db6e36db6d36db6dc6db6da6db6db8db6db4db6db71b6db69b6db6e36db6d36db6dc6db6da6db6db8db6db4db6db71b6db69b6db6e36db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6db
  | 2, 2 => 0x6db6db6db6db6db6db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6dc6db6db4db6db8db6db69b6db71b6db6d36db6e36db6da6db6dc6db6db4db6db8db6db69b6db71b6db6d36db6e36db6da6db6dc6db6db
  | 3, 0 => 0x58634d2db6db6f0c69a5b6db6db18d34b6db6db6f1a696db6db6db34d2db6db6db6e9a5b6db6db6db34b6db6db6db6e96db6db6db6db2db6db6db6db6db6db6db6db6d96db6db6db6db2db6db6db6db65b6db6db6db6cb69b6db6db6d96d36db6db6db2da6db6db6db65b4db6db6db6cb69b6db6db6d96d36dd
  | 3, 1 => 0x6db6db65b4db75b6db6cb69b6eb6db6d96d36dd6db6db2da6dbadb6db65b4db75b6db6cb69b6eb6db6d96d36dd6db6db2da6dbadb6db65b4db75b6db6cb69b6eb6db6db6d36dd6db6db6da6dbadb6db6db4db75b6db6db6db6eb6db6db6db6dd6db6db6db6dbadb6db6db6db75b6db6db6db6eb6db6db6db6db
  | 3, 2 => 0x6db6db6db6db6db6db6db6db6dd6db6db6db6dbadb6db6db6db75b6db6db6db6eb71b6db6db6dd6e36db6db6dbadc6db6db6db75b8db6db6db6eb71b6db6db6dd6e36d96db6dbadc6db2db6db75b8db65b6db6eb71b6cb6db6dd6e36d96db6dbadc6db2db6db75b8db65b6db6eb71b6cb6db6dd6e36d96db6db
  | 4, 0 => 0x6dc5136db6db6db8a26db6db6db7144db6db6db6e289b6db6db6db5136db6db6db6e26db6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6dc6db6db6db4db8db6db6db69b71b
  | 4, 1 => 0x6db6db6da6dc6db6db6db4db8db6db6db69b71b6db6db6d36e36db6db6da6dc6db6db6db4db8db6db6db69b71b6db6db6d36e36db6db6da6dc6db6db6db4db8db6db6db69b71b6db6db6d36e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6db6db6db6db6db6db6db6db6db6db
  | 4, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6da6db6db6db8db4db6db6db71b69b6db6db6e36d36db6db6dc6da6db6db6db8db4db6db6db71b69b6db6db6e36d36db6db6dc6da6db6db6db8db4db6db6db71b69b6db6db
  | 5, 0 => 0x8a36db6db6db6d46db6db6db6db8db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db
  | 5, 1 => 0x6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db
  | 5, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db
  | 6, 0 => 0x8a289b6db6db6d45136db6db6db8a26db6db6db6d44db6db6db6db89b6db6db6db6d36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db
  | 6, 1 => 0x6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db71b6db6db6db6e36db6db6db6dc6db6db6db6db8db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db
  | 6, 2 => 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db6db69b6db6db6db6d36db6db6db6da6db6db6db6db4db6db6db
  | _, _ => 0

def K (i : Fin 7) : Fam 16 := fun j => Matrix.of fun x y =>
  let z := (data i.val j.val) >>> (3*(x.val*18+y.val))
  ((z%8 : ℕ) : ℤ)-3

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def entry (A : Matrix I I ℤ) (x y : I) : ℤ := A x y

theorem symmetric : ∀ i j (x y : I), entry (K i j) x y = entry (K i j) y x := by decide +kernel

theorem null : ∀ (i : Fin 7) (u : Q) (y : I),
    ∑ j, ∑ x, terminal letter j u x * K i j x y = 0 := by
  decide +kernel

def P := shear 16 4 9
def which (b : Bool) : I := if b then 2 else 1

theorem invert : P * P = 1 := by
  ext i j
  exact (by decide +kernel : ∀ x y : I, entry (P*P) x y = entry 1 x y) i j

theorem coordinates : ∀ i j, read which (change P (K i)) j =
    if i=j then 1 else 0 := by decide +kernel

theorem seven : Rect (block 16 true) 7 66 := by
  have h := Seven.extend _ _ (prescribe letter P invert which K symmetric null coordinates)
  simpa [Outputs,Vertex,Nat.mul_comm] using h

end W18

end IntegralSlices.Seven
