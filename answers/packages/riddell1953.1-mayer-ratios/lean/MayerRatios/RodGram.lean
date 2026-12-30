module

public import MayerRatios.RodGramIntegral

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Rod

def coeff (n : ℕ) := (3:ℝ)^n * (n+1:ℝ)^n / n.factorial

def a (n : ℕ) := Real.log (coeff n)

lemma coeff_pos (n : ℕ) : 0 < coeff n := by
  unfold coeff
  positivity

lemma log_formula (n : ℕ) : a n =
    n * Real.log 3 + n * Real.log (n+1:ℝ) - Real.log n.factorial := by
  unfold a coeff
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

lemma log_diff (n : ℕ) :
    a (n+1) - a n = Real.log 3 + ∫ x in (0:ℝ)..1, step n x := by
  rw [log_formula, log_formula, step_integral, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  ring

lemma step_second (n : ℕ) :
    (∫ x in (0:ℝ)..1, step (n+1) x - step n x) =
      (a (n+1+1) - a (n+1)) - (a (n+1) - a n) := by
  rw [intervalIntegral.integral_sub
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (step_continuous _))
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (step_continuous _)),
    log_diff (n+1), log_diff n]
  ring

lemma row_sum (s j : ℕ) :
    (∑ t ∈ range j, ∫ x in (0:ℝ)..1, step (s+t+1) x - step (s+t) x) =
      (a (s+1+j) - a (s+j)) - (a (s+1) - a s) := by
  simp_rw [step_second]
  have h := sum_range_sub (fun t => a (s+t+1) - a (s+t)) j
  simpa only [Nat.add_zero, ← Nat.add_assoc, show s+j+1 = s+1+j by omega] using h

lemma rectangle_integral (i j : ℕ) :
    (∫ x in (0:ℝ)..1, rectangle i j x) = a (i+j) - a i - a j := by
  unfold rectangle
  rw [integral_double (range i) (range j)
    (fun s t x => step (s+t+1) x - step (s+t) x)
    (fun _ _ => (step_continuous _).sub (step_continuous _))]
  simp_rw [row_sum]
  rw [sum_sub_distrib, sum_range_sub (fun s => a (s+j)) i, sum_range_sub a i]
  have hz : a 0 = 0 := by simp [a, coeff]
  rw [hz, zero_add]
  ring

lemma logarithmic_multiplier : Multiplier (fun i j => a (i+j) - a i - a j) := by
  simp_rw [← rectangle_integral]
  exact integrate rectangle rectangle_continuous fun _ hx => rectangle_multiplier hx.1

lemma undo_logs (i j : ℕ) :
    coeff i * coeff j * Real.exp (a (i+j) - a i - a j) = coeff (i+j) := by
  have he (n : ℕ) : Real.exp (a n) = coeff n := Real.exp_log (coeff_pos n)
  rw [Real.exp_sub, Real.exp_sub, he, he, he]
  have hi := coeff_pos i
  have hj := coeff_pos j
  field_simp

end Rod

/-- The rod moment sequence is positive on squares. -/
theorem rod_hankel (k : ℕ) (c : Fin k → ℝ) :
    0 ≤ hankel (fun n => (3:ℝ)^n * (n+1:ℝ)^n / n.factorial) k c := by
  have h := Rod.exp_positive (fun i j => Rod.a (i+j) - Rod.a i - Rod.a j)
    Rod.logarithmic_multiplier k (fun i => c i * Rod.coeff i)
  unfold hankel
  convert h using 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change c i * c j * Rod.coeff (i.val + j.val) = _
  rw [← Rod.undo_logs]
  ring

end
end MayerRatios.Jacobi
