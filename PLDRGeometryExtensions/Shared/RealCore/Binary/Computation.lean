module
public import Mathlib
/-! Packed binary certificates for the centered fourth power.
A single word holds 2048 binary entries of the inverse. The row checker
uses eight lanes for the final three bits of an output coordinate. -/
@[expose] public section
noncomputable section
namespace IntegralSlices.Binary
set_option exponentiation.threshold 2053

abbrev F := ZMod 2

def bit (x j : ℕ) : F := ((Nat.testBit x j).toNat : F)

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (Nat.shiftLeft (f k) (2048*k)) (pack f k)

def spread (m : ℕ) : ℕ := pack (fun i => (Nat.testBit m i).toNat) 8

def target (y : ℕ) := pack (fun k => Nat.shiftLeft 1 (8*y+k)) 8


abbrev Entry := ℕ × ℕ × ℕ

def code (a b : ℕ) : ℕ :=
  Nat.land 255 (Nat.shiftRight 0x504f4d4a474644413534322f1a1917144f4e4c49464543403433312e191816134d4c4b484443423f3231302d171615124a49488041403f802f2e2d8014131280474644413e3d3b382c2b292611100e0b464543403d3c3a372b2a2825100f0d0a4443423f3b3a3936292827240e0d0c0941403f8038373680262524800b0a09803534322f2c2b29262322201d080705023433312e2b2a282522211f1c070604013231302d29282724201f1e1b050403002f2e2d80262524801d1c1b80020100801a19171411100e0b080705028080808019181613100f0d0a0706040180808080171615120e0d0c090504030080808080141312800b0a09800201008080808080 (8*(16*a+b)))

def get (v : ℕ → ℕ) (j x y : ℕ) : ℕ :=
  let a := code (x / 16) (y / 16)
  let b := code (x % 16) (y % 16)
  cond (Nat.ble (Nat.lor a b) 127) (v (j*6561 + a*81 + b + 1)) 0

def color (i : ℕ) : ℕ :=
  Nat.land 31 (Nat.shiftRight 0x9e54061abf40a3bbf5c4333f5ccc0aedc8e12371e58af1a7503b7d4c482b48e1ab71e59616169e9e8ed02712fd50279afd8623bb7dc448fd4cc02b33f50ed0af122bf96d406958658a79a786923796dc796dc86923a79a758658d40692bf960af12f50ed02b33fd4ccdc44823bb7afd8650279712fd8ed0269e9e96161b71e548e1ac482b3b7d41a750e58af12371edc8eccc0a333f5bf5c440a3b61abf9e540 (5*i))

def read (a : ℕ) := Nat.shiftRight a 5
def tag (a : ℕ) := Nat.land a 31
def grade (t y : ℕ) := Nat.xor t (color y)
def cell (v : ℕ → ℕ) (y : ℕ) (e : Entry) := get v (e.1%10) (e.2.1%256) y

def group (v : ℕ → ℕ) (y g : ℕ) : List Entry → ℕ × Bool
  | [] => (0,true)
  | e :: es =>
    let a := cell v y e
    let b := group v y g es
    (Nat.xor (read a * spread e.2.2) b.1,
      (Nat.ble (read a) (2^2048 - 1) && (Nat.beq (tag a) g || Nat.beq a 0)) && b.2)

def valid (v : ℕ → ℕ) (t : ℕ) (es : List Entry) (y : ℕ) : Bool :=
  let p := group v y (grade t y) es
  p.2 && Nat.beq p.1 (target y)

def checked (v : ℕ → ℕ) (t : ℕ) (es : List Entry) :=
  (List.range 256).all (valid v t es)

end IntegralSlices.Binary
