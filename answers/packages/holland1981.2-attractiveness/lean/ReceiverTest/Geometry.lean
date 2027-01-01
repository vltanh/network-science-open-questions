module

public import ReceiverTest.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {V : Type} [Fintype V]

/-- Energy on the entire square with centered receiver effects. See `lem:geometry`. -/
theorem full {V : Type} [Fintype V] (a b : V → ℝ) (hb : ∑ j, b j = 0) :
    energy a b = Fintype.card V * (totalSq a + totalSq b) := by
  unfold energy totalSq
  simp only [add_sq, sum_add_distrib, ← mul_sum, hb, mul_zero, add_zero, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- Diagonal loss for an additive array. See `lem:geometry`. -/
theorem loops {V : Type} [Fintype V] (a b : V → ℝ) :
    totalSq (fun i => a i + b i) ≤ 2 * (totalSq a + totalSq b) := by
  unfold totalSq
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

end ReceiverTest
