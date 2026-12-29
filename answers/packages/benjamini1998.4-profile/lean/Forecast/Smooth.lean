module

public import Forecast.Allocate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Forecast

variable {V : Type} [Fintype V]

open Real

private lemma weighted_cauchy {I : Type} [Fintype I] (w u : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i)^2 ≤ (∑ i, w i * (1+(u i)^2)) * influence w u := by
  have h1 (i : I) : 0 ≤ w i * (1+(u i)^2) :=
    mul_nonneg (hw i) (by positivity)
  have h2 (i : I) : 0 ≤ w i / (1+(u i)^2) :=
    div_nonneg (hw i) (by positivity)
  have h3 (i : I) : √(w i * (1+(u i)^2)) * √(w i / (1+(u i)^2)) = w i := by
    rw [← sqrt_mul (h1 i),show w i * (1+(u i)^2) * (w i / (1+(u i)^2)) =
      (w i)^2 by field_simp, sqrt_sq (hw i)]
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => √(w i * (1+(u i)^2))) (fun i => √(w i / (1+(u i)^2)))
  simpa only [influence, h3, sq_sqrt (h1 _), sq_sqrt (h2 _)] using h

private lemma normal (z u y : ℝ) (hu : u^2 ≤ 2*z^2 + 2*y^2) :
    exp (-(y^2)/2) * (1+u^2) ≤ 5 + 2*z^2 := by
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  have a := add_one_le_exp (y^2/2)
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ exp (y^2/2) - 1 by nlinarith)]

/-- A weighted derivative bounds the Gaussian density on a line. See `lem:slope`. -/
theorem slopeControl (I : Type) [Fintype I] (w z u : I → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, (u i)^2 ≤ 2*(z i)^2 + 2*y^2) :
    Real.exp (-(y^2)/2) * (∑ i, w i)^2 ≤
      (5 * (∑ i, w i) + 2 * residual w z) * influence w u := by
  have h : exp (-(y^2)/2) * (∑ i, w i * (1+(u i)^2)) ≤
      5 * (∑ i, w i) + 2 * residual w z := by
    unfold residual
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (normal _ _ _ (hu i)) (hw i)]
  have hp : 0 ≤ influence w u :=
    sum_nonneg (fun i _ => div_nonneg (hw i) (by positivity))
  apply (mul_le_mul_of_nonneg_left (weighted_cauchy w u hw) (exp_pos (-(y^2)/2)).le).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h hp

end Forecast
