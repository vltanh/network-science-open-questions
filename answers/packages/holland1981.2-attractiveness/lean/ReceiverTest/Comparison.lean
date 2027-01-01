module

public import ReceiverTest.Column

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {V : Type} [Fintype V]

/-- Cancellation of the interpolated quadratic derivative. See `lem:remainder`. -/
theorem envelope (b u v w M R : ℝ) (h₁ : |2*b-u| ≤ R)
    (h₂ : |u-v| ≤ M) (h₃ : w = -2*b + v) :
    |w| ≤ M + R := by
  rw [h₃, abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

/-- Comparison of the Taylor remainders on a single jump. See `lem:remainder`. -/
theorem jump (p q a b x L E : ℝ) (hp : 0 ≤ p) (hq : |p-q| ≤ x)
    (ha : |a-b| ≤ E) (hb : |b| ≤ L) :
    |p*a-q*b| ≤ p*E+x*L := by
  rw [show p*a-q*b = p*(a-b)+(p-q)*b by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg hp]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hp)
    (mul_le_mul hq hb (abs_nonneg _) ((abs_nonneg _).trans hq))

end ReceiverTest
