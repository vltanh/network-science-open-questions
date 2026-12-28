module

public import DyadScore.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScore

variable {V : Type} [Fintype V]

/-- Centering and variance of the projected dyad contribution. See `lem:moments`. -/
theorem moments (p q a b : ℝ) :
    dyad p q (innovation p q a b) = 0 ∧
    dyad p q (fun x y => (innovation p q a b x y)^2) =
      variance p * a^2 + variance q * b^2 + variance p * variance q := by
  unfold dyad innovation variance
  constructor <;> ring

/-- Orthogonality minimizes the weighted squared norm over admissible shifts. See `lem:minimum`. -/
theorem minimum {V : Type} [Fintype V] (v w h : V → ℝ)
    (hv : ∀ i, 0 ≤ v i) (ho : bracket v w h = 0) :
    bracket v w w ≤ bracket v (fun i => w i + h i) (fun i => w i + h i) := by
  unfold bracket at *
  calc
    _ = ∑ i, (v i*w i*w i + 2*(v i*w i*h i)) := by
      rw [sum_add_distrib, ← mul_sum, ho]
      ring
    _ ≤ _ := sum_le_sum fun i _ => by nlinarith [mul_nonneg (hv i) (sq_nonneg (h i))]

end DyadScore
