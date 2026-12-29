module

public import EdgeOrders.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type}

/-- Tangent inequality for a bad-pair fraction. See `lem:tangent`. -/
theorem tangent (x z : ℝ) (hx : x < 1) (hz : z < 1) :
    -Real.log (1-z) + (x-z)/(1-z) ≤ -Real.log (1-x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hx) (sub_pos.mpr hz))
  rw [Real.log_div (by linarith) (by linarith)] at h
  have h' : (1-x)/(1-z) - 1 = -((x-z)/(1-z)) := by
    field_simp
    ring
  linarith

/-- The logarithm of a finite average. See `lem:logAverage`. -/
theorem logAverage {V : Type} [Fintype V] (r x : V → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hx : ∀ i, 0 < x i) (ha : 0 < ∑ i, r i * x i) :
    ∑ i, r i * Real.log (x i) ≤ Real.log (∑ i, r i * x i) := by
  let M := ∑ i, r i * x i
  have hM : 0 < M := ha
  calc
    _ ≤ ∑ i, (r i * Real.log M + r i * x i / M - r i) := by
      refine sum_le_sum fun i _ => ?_
      have h := Real.log_le_sub_one_of_pos (div_pos (hx i) hM)
      rw [Real.log_div (hx i).ne' hM.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h (hr i)
      rw [mul_sub, mul_sub, mul_one, ← mul_div_assoc] at h'
      linarith
    _ = Real.log M := by
      simp only [div_eq_mul_inv, sum_sub_distrib, sum_add_distrib, ← sum_mul, hs]
      rw [← div_eq_mul_inv]
      change 1 * Real.log M + M / M - 1 = _
      rw [div_self hM.ne']
      ring

/-- Decompose a forbidden pair about the sampling fraction. See `lem:expansion`. -/
theorem expansion (p z x y : ℝ) :
    (1-p-z)*(p+x)*(p+y) =
      (1-p)*p^2 + ((1-p)*p*(x+y)-z*p^2)
        + (1-p)*x*y - p*z*(x+y) - z*x*y := by
  ring

end EdgeOrders
