module

public import Band.Windows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Band

variable {V : Type} [Fintype V]

/-- Interpolation gives the gain for a private pair of coefficients. See `lem:saving`. -/
theorem saving (m u h z : ℕ) (ε y : ℝ) (hm : 0 < m) (_he : 0 < ε)
    (_hy : 0 < y) (hp : 1 ≤ ε*m*y^9) :
    variation m u (u+h) z ^ 3 ≤
      (2*(m:ℝ)^2*ε*y^15)^3 * (ε*h)^2 := by
  obtain ⟨hb, hd⟩ := cancellation m u h z
  have h₀ : 0 ≤ variation m u (u+h) z := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ = variation m u (u+h) z * variation m u (u+h) z ^ 2 := by ring
    _ ≤ (2*(m:ℝ)) * (2*(h:ℝ))^2 := by gcongr
    _ ≤ (2*(m:ℝ)) * (2*(h:ℝ))^2 * (ε*m*y^9)^5 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
    _ = _ := by ring

end Band
