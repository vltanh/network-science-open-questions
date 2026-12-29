module

public import HighConnectivity.Incidences

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HighConnectivity

variable {V : Type}

/-- Convert weighted forward and reverse switching counts into growth of a layer. See `lem:switch`. -/
theorem switchBound {I J : Type} (A : Finset I) (B : Finset J)
    (p : I → ℝ) (q : J → ℝ) (s : I → J → ℝ) (L R : ℝ)
    (hl : 0 < L) (hr : 2*R ≤ L) (hq : ∀ j ∈ B, 0 ≤ q j)
    (hf : ∀ i ∈ A, L * p i ≤ ∑ j ∈ B, s i j)
    (hb : ∀ j ∈ B, ∑ i ∈ A, s i j ≤ R * q j) :
    2 * ∑ i ∈ A, p i ≤ ∑ j ∈ B, q j := by
  have ht : L * ∑ i ∈ A, p i ≤ R * ∑ j ∈ B, q j := by
    rw [mul_sum, mul_sum]
    exact (sum_le_sum hf).trans (by rw [sum_comm]; exact sum_le_sum hb)
  apply le_of_mul_le_mul_left _ hl
  linarith [mul_le_mul_of_nonneg_right hr (sum_nonneg hq)]

/-- Maintain a linear supply of marked edges on one side of the cut. See `lem:expansion`. -/
theorem expansionStep (q t a x w : ℝ) (hq : 0 < q)
    (ha : 0 < a) (he : t ≤ a*q/2) (hx : 2*a*q ≤ x) (hw : 2*w + t = x) :
    a*q/2 ≤ w := by
  linarith [mul_pos ha hq]

end HighConnectivity
