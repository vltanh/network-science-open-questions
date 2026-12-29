module

public import SiteClusters.Invert

@[expose] public section
open Finset PowerSeries
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace SiteClusters

variable {V : Type}

/-- The primitive has no division by the shortcut rate. See `lem:prim`. -/
theorem primitive (s : ℝ) : derivative (prim s) = scaled s := by
  ext n
  rw [coeff_derivative]
  simp [prim,scaled,coeff_rescale,coeff_exp,Nat.factorial_succ]
  field_simp

/-- A power of the shortcut factor rescales its exponential. See `lem:power`. -/
theorem powers (F : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0) (m : ℕ) :
    (kernel F c s)^m = C (c^m) * (scaled (m*s)).subst F := by
  have hf' : HasSubst F := HasSubst.of_constantCoeff_zero hf
  unfold kernel
  rw [mul_pow,←map_pow,←subst_pow hf']
  have he : (scaled s)^m = scaled (m*s) := by
    unfold scaled
    rw [←map_pow,exp_pow_eq_rescale_exp]
    ext i
    simp only [coeff_rescale,mul_pow]
    ring
  rw [he]

/-- The coefficient at the implicit argument equals a direct primitive coefficient. See `thm:compound`. -/
theorem compound (F T : ℝ⟦X⟧) (c s : ℝ) (hf : constantCoeff F = 0)
    (h : T = X * (kernel F c s).subst T) (n : ℕ) :
    coeff (n+1) (F.subst T) = c^(n+1) * coeff (n+1) ((prim ((n+1 : ℕ)*s)).subst F) := by
  have ht : HasSubst F := HasSubst.of_constantCoeff_zero hf
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 from by positivity)
  rw [lagrange T _ _ h,powers F c s hf]
  have eq : derivative F * (C (c^(n+1)) * (scaled ((n+1:ℕ)*s)).subst F) =
      C (c^(n+1)) * derivative ((prim ((n+1:ℕ)*s)).subst F) := by
    rw [derivative_subst ht,primitive]
    ring
  rw [eq,coeff_C_mul,coeff_derivative]
  ring

end SiteClusters
