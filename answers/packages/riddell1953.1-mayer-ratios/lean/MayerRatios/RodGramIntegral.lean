module

public import MayerRatios.RodGramKernel

@[expose] public section

namespace MayerRatios.Jacobi.Rod

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Integrand of the first log difference, with the length term removed. -/
def step (n : ℕ) (x : ℝ) := (n+1:ℝ) * (n+1+x:ℝ)⁻¹

lemma step_continuous (n : ℕ) : ContinuousOn (step n) (Set.Icc 0 1) := by
  unfold step
  refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
  intro x hx
  have := hx.1
  positivity

lemma step_integral (n : ℕ) :
    (∫ x in (0:ℝ)..1, step n x) =
      (n+1:ℝ) * Real.log ((n+1+1:ℝ)/(n+1:ℝ)) := by
  unfold step
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun y : ℝ => y⁻¹) (n+1:ℝ),
    add_zero, integral_inv_of_pos (by positivity) (by positivity)]

lemma power_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ y in (0:ℝ)..1, y ^ r) = (r+1)⁻¹ := by
  rw [integral_rpow (Or.inl (by linarith : -1 < r)), Real.one_rpow,
    Real.zero_rpow (by positivity : r+1 ≠ 0), sub_zero, one_div]

lemma weighted_power {r : ℝ} (hr : 0 ≤ r) :
    (∫ y in (0:ℝ)..1, y ^ r * (1-y)) = (r+1)⁻¹ - (r+1+1)⁻¹ := by
  have hr' : 0 ≤ r+1 := by positivity
  rw [← power_integral hr, ← power_integral hr',
    ← intervalIntegral.integral_sub ((Real.continuous_rpow_const hr).intervalIntegrable _ _)
      ((Real.continuous_rpow_const hr').intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro y hy
  dsimp
  rw [Real.rpow_add_of_nonneg hy.1 hr zero_le_one, Real.rpow_one]
  ring

def density (x y : ℝ) := x * (y ^ x * (1-y))

lemma density_continuous {x : ℝ} (hx : 0 ≤ x) : Continuous (density x) := by
  exact continuous_const.mul ((Real.continuous_rpow_const hx).mul (by fun_prop))

lemma step_sub (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    step (n+1) x - step n x =
      x * (((n:ℝ) + x + 1)⁻¹ - ((n:ℝ) + x + 1 + 1)⁻¹) := by
  have h (m : ℕ) : step m x = 1 - x * ((m:ℝ) + x + 1)⁻¹ := by
    unfold step
    rw [show (m:ℝ) + x + 1 = (m:ℝ) + 1 + x by ring]
    field_simp
    ring
  rw [h, h, Nat.cast_add, Nat.cast_one,
    show (n:ℝ) + 1 + x + 1 = (n:ℝ) + x + 1 + 1 by ring]
  ring

lemma step_diff (s t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    step (s+t+1) x - step (s+t) x =
      ∫ y in (0:ℝ)..1, density x y * (y ^ s * y ^ t) := by
  rw [step_sub _ hx, ← weighted_power (by positivity : 0 ≤ ((s+t:ℕ):ℝ) + x),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro y hy
  dsimp [density]
  rw [Real.rpow_add_of_nonneg hy.1 (by positivity) hx, Real.rpow_natCast, pow_add]
  ring

/-- A rectangular partial sum of the second differences. -/
def rectangle (i j : ℕ) (x : ℝ) :=
  ∑ s ∈ range i, ∑ t ∈ range j, (step (s+t+1) x - step (s+t) x)

lemma rectangle_continuous (i j : ℕ) :
    ContinuousOn (rectangle i j) (Set.Icc 0 1) :=
  continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
    (step_continuous _).sub (step_continuous _)

def geomSum (i : ℕ) (y : ℝ) := ∑ s ∈ range i, y ^ s

lemma geomSum_continuous (i : ℕ) : Continuous (geomSum i) := by
  unfold geomSum
  fun_prop

lemma rectangle_eq (i j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rectangle i j x =
      ∫ y in (0:ℝ)..1, density x y * (geomSum i y * geomSum j y) := by
  unfold rectangle
  simp_rw [step_diff _ _ hx]
  rw [← integral_double (range i) (range j)
      (fun s t y => density x y * (y ^ s * y ^ t))
      (fun s t => ((density_continuous hx).mul (by fun_prop)).continuousOn)]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp [geomSum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

lemma rectangle_multiplier {x : ℝ} (hx : 0 ≤ x) :
    Multiplier (fun i j => rectangle i j x) := by
  simp_rw [rectangle_eq _ _ hx]
  refine integrate (fun i j y => density x y * (geomSum i y * geomSum j y)) ?_ ?_
  · intro i j
    exact ((density_continuous hx).mul ((geomSum_continuous i).mul
      (geomSum_continuous j))).continuousOn
  · intro y hy
    refine rank_one (density x y) ?_ (fun i => geomSum i y)
    exact mul_nonneg hx (mul_nonneg (Real.rpow_nonneg hy.1 _) (sub_nonneg.mpr hy.2))

end
end MayerRatios.Jacobi.Rod
