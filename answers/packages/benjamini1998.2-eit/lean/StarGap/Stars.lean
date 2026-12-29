module

public import StarGap.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V : Type}

/-- All atom weights have a uniform positive lower bound. See `sec:parity`. -/
theorem atoms (a b d : ℕ) (r s h : ℝ) (ha : a+b ≤ d)
    (hh : 0 < h) (hr : h ≤ r) (hr' : h ≤ 1-r) (hs : 0 ≤ s) (hs' : s ≤ h^d / 2) :
    h^d / 2 ≤ weight a b r s := by
  have h' : h ≤ 1 := by linarith
  have hprod : h^d ≤ r^a * (1-r)^b := by
    apply (pow_le_pow_of_le_one hh.le h' ha).trans
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hh.le hr a)
      (pow_le_pow_left₀ hh.le hr' b) (by positivity) (pow_nonneg (hh.le.trans hr) _)
  have hneg : (-1:ℝ)^a ≤ 1 := (le_abs_self _).trans (abs_neg_one_pow a).le
  unfold weight
  linarith [mul_le_mul_of_nonneg_left hneg hs]

/-- Sum out every unspecified port. See `sec:parity`. -/
theorem cylinder (a b n : ℕ) (r s : ℝ) :
    cyl a b n r s = r^a * (1-r)^b - if n = 0 then s * (-1)^a else 0 := by
  calc
    _ = r^a * (1-r)^b * (r+(1-r))^n - s * (-1)^a * ((-1:ℝ)+1)^n := by
      rw [add_pow, add_pow (-1:ℝ) 1, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      unfold weight
      simp only [pow_add, one_pow]
      ring
    _ = _ := by
      rw [show r + (1-r) = 1 by ring, show (-1:ℝ)+1 = 0 by ring, one_pow, mul_one]
      split
      · rename_i h
        simp [h]
      · rename_i h
        simp [zero_pow h]

/-- Compute the probability of joining two nonempty groups of ports. See `sec:parity`. -/
theorem ports (a b c : ℕ) (r s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    joinMass a b c r s = (1-(1-r)^a) * (1-(1-r)^b) - if c = 0 then s else 0 := by
  have hac : a+c ≠ 0 := by omega
  have hbc : b+c ≠ 0 := by omega
  unfold joinMass
  rw [cylinder, cylinder, cylinder]
  simp only [pow_zero, one_mul, mul_one, hac, hbc, ite_false, pow_add]
  ring

end StarGap
