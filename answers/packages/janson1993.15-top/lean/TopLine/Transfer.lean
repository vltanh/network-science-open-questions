module

public import TopLine.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopLine


/-- Eliminating the previous level gives a recurrence at fixed excess. See `thm:transfer`. -/
theorem eliminate (n v m z q a b c : ℝ)
    (hv : n*q = v*q + (v+m+3/2)*a + (m+3/2)*b + z)
    (he : 2*m*z = (v+1)^2*a + one m (v+1)*b + two m*c) :
    2*m*(n-v)*q = left m v*a + middle m v*b + two m*c := by
  unfold left middle
  linear_combination 2*m*hv + he

/-- Quadratic bounds on the recurrence coefficients. See `lem:coefficients`. -/
theorem coefficients (m v : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m) :
    0 ≤ left m v ∧ left m v ≤ 30*m^2 ∧
    0 ≤ middle m v ∧ middle m v ≤ 30*m^2 ∧
    m^2 ≤ two m ∧ two m ≤ 30*m^2 := by
  have hpos : 0 ≤ m := by linarith
  have hsq : m ≤ m^2 := by nlinarith
  have hv2 : v^2 ≤ m^2 := by nlinarith
  have hv3 : m*v ≤ m^2 := by nlinarith
  unfold left middle one two
  refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩ <;> nlinarith

/-- The last term of the recurrence controls the third factorial moment. See `lem:cubic`. -/
theorem cubic (n v m q a b c : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 2*m*(n-v)*q = left m v*a + middle m v*b + two m*c) :
    m*c ≤ 2*n*q := by
  obtain ⟨hl, _, hd, _, ht, _⟩ := coefficients m v hm hv hu
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
  calc
    m * (m*c) = m^2*c := by ring
    _ ≤ two m*c := mul_le_mul_of_nonneg_right ht hc
    _ ≤ 2*m*(n-v)*q := by
      rw [h]
      exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hl ha) (mul_nonneg hd hb))
    _ ≤ m*(2*n*q) := by nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ m by linarith) hv) hq]

/-- The first two moments one step ahead bound the backward ratio. See `lem:ratio`. -/
theorem ratio (n v m M q a b c : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m)
    (hn : 2*v ≤ n) (hM : 1 ≤ M) (he : (m+1)*M^3 = n)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 2*m*(n-v)*q = left m v*a + middle m v*b + two m*c)
    (hs : b+c ≤ 34*M^2*a) : M*q ≤ 1050*a := by
  obtain ⟨_, hl, _, hd, _, ht⟩ := coefficients m v hm hv hu
  have m0 : 0 < m := by linarith
  have M0 : 0 < M := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < m^2*M^2 by positivity)
  calc
    m^2*M^2 * (M*q) = m*(m*M^3)*q := by ring
    _ ≤ m*n*q := by
      apply mul_le_mul_of_nonneg_right _ hq
      apply mul_le_mul_of_nonneg_left _ m0.le
      rw [← he]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 2*m*(n-v)*q := by
      apply mul_le_mul_of_nonneg_right _ hq
      nlinarith
    _ ≤ 30*m^2*(a+(b+c)) := by
      rw [h]
      linarith [mul_le_mul_of_nonneg_right hl ha, mul_le_mul_of_nonneg_right hd hb,
        mul_le_mul_of_nonneg_right ht hc]
    _ ≤ 30*m^2*(35*M^2*a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ M^2 by nlinarith) ha]
    _ = m^2*M^2 * (1050*a) := by ring

end TopLine
