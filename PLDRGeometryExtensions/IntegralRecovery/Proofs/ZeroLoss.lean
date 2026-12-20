module

public import Proofs.Grid
public import SliceCore.IntegralSolution

@[expose] public section
noncomputable section
open Matrix Finset IntegralSlices
namespace PLGADistortion
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {d N m a b : ℕ} {c ints noG : Bool}

theorem zero_loss (hd : 1 ≤ d) (hn : 1 ≤ N) (hm : ceiling d c N ≤ m) :
    distortion T d N m a b c ints noG = 0 := by
  obtain ⟨A,B,L,h⟩ := (integerAllPowers d N hd hn c m T).1.mpr hm
  let Y := token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℝ)
  have him : imageOf d N m c ints Y := by
    refine ⟨fun j => castZ (A j),castZ B,fun j => castZ (L j),
      fun j _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun j _ => ⟨_,rfl⟩,?_⟩
    ext ⟨⟨t,x⟩,⟨u,y⟩⟩ z
    have he := congrArg (fun M => ((M ((t,x),(u,y)) z : ℚ) : ℝ)) h.symm
    simpa [Y,source,token,castZ,asRat,Matrix.sum_apply,Matrix.mul_apply,kronecker,
      Matrix.one_apply,apply_ite Rat.cast] using he
  have hz : 0 ∈ lossSet T d N m a b c ints noG := by
    refine ⟨(2:ℤ)^b • token T (1 : Matrix (W d N × W d N) (W d N × W d N) ℤ),
      0,Y,0,him,?_,fun _ => rfl,?_,?_⟩
    · ext ⟨⟨t,x⟩,⟨u,y⟩⟩ z
      simp [castZ,token,Y,Matrix.one_apply]
    · simp [castZ,Y]
    · simp [errorMass,mass,slice]
  have hlo : ∀ x ∈ lossSet T d N m a b c ints noG, 0 ≤ x := by
    rintro x ⟨Z,H,D,E,_,_,_,_,rfl⟩
    unfold errorMass mass normSq
    positivity
  exact le_antisymm (csInf_le ⟨0,hlo⟩ hz) (le_csInf ⟨0,hz⟩ hlo)

/-- For positive power and divisibility exponent the minimum is zero exactly at or above the ceiling. -/
theorem zero_loss_iff (hd : 1 ≤ d) (hn : 1 ≤ N) (ha : 0 < a) :
    distortion T d N m a b c ints noG = 0 ↔ ceiling d c N ≤ m := by
  refine ⟨fun hz => ?_, zero_loss hd hn⟩
  have h := grid_lower (T:=T) (N:=N) (m:=m) (b:=b) (c:=c) (ints:=ints) (noG:=noG) hd ha
  rw [hz, div_le_iff₀ (by positivity), zero_mul, ideal, max_le_iff] at h
  have h' := mul_le_mul_of_nonneg_right (sub_nonpos.mp h.2)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (W d N × W d N)))
  rw [one_mul, mul_assoc, dim_formula] at h'
  simp only [W, Index, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h'
  rw [ceiling_le]
  exact_mod_cast h'

end PLGADistortion
