module

public import Triples.Attainable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
open Finset
open scoped Classical

namespace Triples

/-- An explicit order bound below the endpoint. See `thm:subcritical`. -/
theorem subcriticalOrder (V : Type) [Fintype V] (a : V → ℤ) (m : ℕ) (T : ℤ)
    (hm : 0 < m) (hv : ValidList a m T) (c : ℝ) (hc : c < 18) (hT : (T:ℝ) = c*m) :
    (m:ℝ) ≤ 3/(18-c) := by
  have h := meanBound V a m T hm hv
  have h₁ : 18*(m:ℤ) ≤ T+3 := by omega
  have h₂ : 18*(m:ℝ) ≤ (T:ℝ)+3 := by exact_mod_cast h₁
  rw [hT] at h₂
  rw [le_div_iff₀ (sub_pos.mpr hc)]
  linarith

end Triples
