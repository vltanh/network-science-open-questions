module

public import ReceiverTest.Geometry

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {V : Type} [Fintype V]

/-- Least weighted error of fitting a mutual indicator by an affine function. See `lem:interaction`. -/
theorem interaction (p q r s m a b c : ℝ) (hm : 0 ≤ m)
    (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r) (hs : m ≤ s) :
    m / 4 ≤ loss p q r s a b c := by
  have h : 1/4 ≤ c^2+(a+c)^2+(b+c)^2+(1-a-b-c)^2 := by
    nlinarith [sq_nonneg (c+1/4),sq_nonneg (a+c-1/4),sq_nonneg (b+c-1/4),
      sq_nonneg (1-a-b-c-1/4)]
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left h hm, mul_le_mul_of_nonneg_right hp (sq_nonneg c),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (a+c)),mul_le_mul_of_nonneg_right hr (sq_nonneg (b+c)),
    mul_le_mul_of_nonneg_right hs (sq_nonneg (1-a-b-c))]

/-- Upper bound for a concave quadratic gain. See `lem:profile`. -/
theorem profile (u t a : ℝ) (ha : 0 < a) :
    2*u*t - a*t^2 ≤ u^2/a := by
  rw [le_div_iff₀ ha]
  nlinarith only [sq_nonneg (a*t-u)]

end ReceiverTest
