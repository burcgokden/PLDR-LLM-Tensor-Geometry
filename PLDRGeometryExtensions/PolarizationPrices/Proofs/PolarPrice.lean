module
public import Proofs.FeaturePrice

@[expose] public section
noncomputable section
namespace PLGAPrice
open Matrix Finset Filter Topology
variable {E A B C K I : Type}
open Real IntegralSlices
open scoped Classical
variable {d : ℕ} {c : Bool}

theorem polarized_prices (P : Price (1/2) (1/2) (1/2)) (T : Type) [Fintype T] [Nonempty T]
    (hd : 1 ≤ d) (c : Bool) :
    bits ((Fintype.card T : ℝ) * count d c) <
      bits (Fintype.card T) + entropy (marginal (uniformLaw d c) fst) / log 2 + bits (count d c)/2 ∧
    bits (Fintype.card T) + entropy (marginal (uniformLaw d c) fst) / log 2 + bits (count d c)/2 ≤
      P.H (gram d c T) / log 2 ∧
    P.H (gram d c T) / log 2 ≤ bits ((Fintype.card T : ℝ) * width d^2) := by
  have ht : 0 < (Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < (count d c:ℝ) := by exact_mod_cast positive d c
  have hw := width_large d
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold bits
  rw [log_mul ht.ne' hr.ne',log_mul ht.ne' (by positivity),log_pow,token_price]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> field_simp
  · linarith [uniform_input hd c]
  · linarith [price_uniform P d c,from_feature P d c]
  · linarith [to_feature P d c]

theorem centered_price (P : Price (1/2) (1/2) (1/2)) (T : Type) [Fintype T] [Nonempty T]
    (d : ℕ) :
    bits (Fintype.card T) + bits (width d^2-1) + bits ((width d+1)/(2*width d))/2 ≤
      P.H (gram d true T) / log 2 := by
  have h := tight_price P (pair_support d true) (tight_pairs d true) (optimal_law d)
  have eq := (centered_optimum d).2.2.1
  unfold objective bestValue at eq
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  rw [token_price]
  unfold bits
  field_simp
  rw [mul_comm (2:ℝ) (width d)] at eq
  linarith [from_feature P d true]

/-- Scalar integer version with one index per supported triple. -/
theorem tight_scalar [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    {F : Tri A B C} {a b c : ℝ} (P : Price a b c)
    (x : E → A) (y : E → B) (z : E → C) (h : support F x y z)
    (hi : Function.Injective fun e => (x e,y e,z e))
    (f : A → ℤ) (g : B → ℤ) (k : C → ℤ) (hf : Function.Injective f)
    (hg : Function.Injective g) (hk : Function.Injective k)
    (hs : ∀ e, f (x e)+g (y e)+k (z e)=0) (p : E → ℝ) (hp : law p) :
    a * entropy (marginal p x) + b * entropy (marginal p y) +
      c * entropy (marginal p z) ≤ P.H F := by
  refine tight_price P h ⟨Unit,inferInstance,fun i _ => f i,fun j _ => g j,?_,?_⟩ hp
  · intro i j h₁ h₂
    have ha : f (x i) = f (x j) := congrFun h₁ ()
    have hb : g (y i) = g (y j) := congrFun h₂ ()
    have hc : k (z i) = k (z j) := by linarith [hs i,hs j]
    exact hi (Prod.ext (hf ha) (Prod.ext (hg hb) (hk hc)))
  · intro i j he
    funext u
    have hh := hs i
    rw [he] at hh
    change f (x i)+g (y i) = f (x j)+g (y j)
    linarith [hs j]

end PLGAPrice
