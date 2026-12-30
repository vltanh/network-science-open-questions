module

public import ClusterLaw.Defs

@[expose] public section
open Finset
open Filter PowerSeries
open scoped Classical
noncomputable section

namespace ClusterLaw


theorem euler_coeff (f : ℝ⟦X⟧) (n : ℕ) : coeff n (euler f) = n * coeff n f := by
  cases n with
  | zero => rw [euler, coeff_zero_X_mul,Nat.cast_zero,zero_mul]
  | succ n =>
    rw [euler, coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

private def raw (a : ℝ) (n : ℕ) : ℝ :=
  ((if n = 1 then 1 else 0) +
    a * ∑ p ∈ antidiagonal n,
      if _h : p.1 < n ∧ p.2 < n then (p.1:ℝ) * raw a p.1 * raw a p.2 else 0) / (1+a*n)
termination_by n
decreasing_by all_goals omega

private theorem raw_zero (a : ℝ) : raw a 0 = 0 := by
  rw [raw]
  simp

/-- A triangular recursion constructs a formal solution. See `lem:existence`. -/
theorem existence (a : ℝ) (ha : 0 ≤ a) : ∃ f, equation a f := by
  refine ⟨mk (raw a),?_⟩
  unfold equation
  apply PowerSeries.ext
  intro n
  rw [mul_assoc (C a) _ (mk _),map_add,map_add,coeff_mk,coeff_C_mul,euler_coeff,coeff_mk,
      coeff_X,coeff_C_mul,PowerSeries.coeff_mul]
  simp only [euler_coeff, coeff_mk]
  have hp : 0 < 1 + a*n := by positivity
  have h : raw a n * (1+a*n) = (if n = 1 then 1 else 0) +
      a * ∑ p ∈ antidiagonal n, (p.1:ℝ) * raw a p.1 * raw a p.2 := by
    conv_lhs => lhs; rw [raw]
    rw [div_mul_cancel₀ _ hp.ne']
    congr 2
    refine sum_congr rfl fun p h => ?_
    have := mem_antidiagonal.mp h
    by_cases hm : p.1 < n ∧ p.2 < n
    · simp [hm]
    rw [dite_eq_right hm]
    rcases (show p.1 = 0 ∨ p.2 = 0 by omega) with h|h <;> simp [h,raw_zero]
  linarith

theorem initial {a : ℝ} {f : ℝ⟦X⟧} (hf : equation a f) : constantCoeff f = 0 := by
  have h := congrArg constantCoeff hf
  simpa [euler] using h

theorem support {a : ℝ} {f : ℝ⟦X⟧} (hf : equation a f) {n j : ℕ}
    (h : n < j) : coeff n (f^j) = 0 :=
  coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast h)
    (le_order_pow_of_constantCoeff_eq_zero j (initial hf)))

theorem row_zero {a : ℝ} {f : ℝ⟦X⟧} (hf : equation a f) (i : ℕ) :
    coeff 0 (f^i) = if i = 0 then 1 else 0 := by
  rcases i with _|i
  · simp [PowerSeries.coeff_one]
  rw [support hf (by omega),ite_eq_right (by omega)]

private theorem power_euler (f : ℝ⟦X⟧) (k j : ℕ) :
    coeff k (euler f * f^j) = (k:ℝ)/(j+1) * coeff k (f^(j+1)) := by
  have h : euler (f^(j+1)) = C (j+1:ℝ) * (euler f * f^j) := by
    rw [euler,euler,derivative_pow,Nat.add_sub_cancel,Nat.cast_succ,map_add,map_one,map_natCast]
    ring
  have h₁ := congrArg (coeff k) h
  rw [euler_coeff,coeff_C_mul] at h₁
  field_simp
  linarith

/-- Multiplication by powers gives the linear flux identity. See `lem:flux`. -/
theorem flux (a : ℝ) (f : ℝ⟦X⟧) (hf : equation a f) (k j : ℕ) :
    (1 + a*(k+1:ℝ)/(j+1)) * coeff (k+1) (f^(j+1)) =
      coeff k (f^j) + a*(k+1:ℝ)/(j+2) * coeff (k+1) (f^(j+2)) := by
  have h : f^(j+1) + C a * (euler f * f^j) =
      X * f^j + C a * (euler f * f^(j+1)) := by
    rw [pow_succ',← mul_assoc,← add_mul,hf,add_mul]
    ring
  have h₁ := congrArg (coeff (k+1)) h
  rw [map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,power_euler,power_euler] at h₁
  push_cast at h₁
  convert h₁ using 1 <;> ring

end ClusterLaw
