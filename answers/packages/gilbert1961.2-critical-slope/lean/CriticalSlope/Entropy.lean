module

public import CriticalSlope.Marked

public section

open Real

namespace CriticalSlope

/-- An entropy estimate using the volume visited at criticality bounds
the increase in the arm probability. -/
theorem entropy_cost {x p r z h K A : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hr : 0 < r)
    (hz : 0 < z) (hk : 0 ≤ K) (ha : 0 ≤ A) (arm : p ≤ K*z)
    (balance : h^2*r^2*z = 1)
    (entropy : (x-p)^2 ≤ A*h^2*x*r^2*p^2) :
    x ≤ (2*K+4*A*K^2)*z := by
  rw [add_mul]
  rcases le_or_gt x (2*p) with s|s
  · exact (s.trans (by linarith : 2*p ≤ 2*K*z)).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_left (by positivity) |>.trans' _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 2*p) s)
  calc
    _ ≤ 4 * (x-p)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr s.le) (show 0 ≤ 3*x-2*p by linarith)]
    _ ≤ 4 * (A*h^2*x*r^2*(K*z)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact entropy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp arm 2)
        (by positivity))
    _ = x * (4*A*K^2*z) * (h^2*r^2*z) := by ring
    _ = _ := by rw [balance, mul_one]

theorem entropy_power {b K A h u : ℝ} (hb : b < 2) (hk : 0 ≤ K) (ha : 0 ≤ A) (hh : 0 < h)
    (input : ∀ r : ℝ, 1 ≤ r → ∃ x p : ℝ, 0 ≤ x ∧ 0 ≤ p ∧ u ≤ x ∧ p ≤ K*r^(-b) ∧
      (x-p)^2 ≤ A*h^2*x*r^2*p^2) (small : h ≤ 1) :
    u ≤ (2*K+4*A*K^2)*h^(2*b/(2-b)) := by
  have hd : 0 < 2-b := sub_pos.mpr hb
  let r := h^(-2/(2-b))
  have one : 1 ≤ r := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh small (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le)
  obtain ⟨x,p,hx,hp,ux,arm,e⟩ := input r one
  have hr : 0 < r := one_pos.trans_le one
  have balance : h^2*r^2*r^(-b) = 1 := by
    rw [mul_assoc, ← Real.rpow_two r, ← Real.rpow_add hr]
    unfold r
    rw [← Real.rpow_mul hh.le]
    rw [show -2/(2-b)*(2+-b) = -2 by field_simp; ring, Real.rpow_neg hh.le]
    norm_num
    field_simp
  have res := entropy_cost hx hp hr (by positivity) hk ha arm balance e
  unfold r at res
  rw [← Real.rpow_mul hh.le, show -2/(2-b)*-b = 2*b/(2-b) by ring] at res
  exact ux.trans res

end CriticalSlope
