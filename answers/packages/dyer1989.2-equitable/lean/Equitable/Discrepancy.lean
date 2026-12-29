module

public import Equitable.Rows

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Equitable

variable {V : Type} [Fintype V]

/-- Cauchy bounds the excess of any rectangle. See `thm:rectangle`. -/
theorem rectangle (I J : Type) [Fintype J] (A : I → J → ℝ)
    (S : Finset I) (T : Finset J) (m b : ℝ) (hm : 0 ≤ m)
    (h : ∀ i j, dotRow (A i) (A j) ≤ b + if i = j then m else 0) :
    (excess A S T)^2 ≤ T.card * (S.card * m + (S.card : ℝ)^2 * b) := by
  have hh := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (col A S)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (col A S j))).trans
    (energy I J A S m b hm h)

/-- The discrepancy bound is linear in the larger side. See `lem:scale`. -/
theorem scale (k t r m b E z : ℝ) (hk : 0 ≤ k) (hr : k ≤ r) (hrm : r ≤ m)
    (ht : t ≤ r) (hb : 1 ≤ b) (he : 0 ≤ E) (hE : E^2 = 2*b*m)
    (hz : z^2 ≤ t * (k*m + k^2*b)) : |z| ≤ E*r := by
  have r0 := hk.trans hr
  have m0 := r0.trans hrm
  have b0 : 0 ≤ b := by linarith
  have eb : k*m ≤ b*m*r := by
    calc
      _ ≤ r*m := mul_le_mul_of_nonneg_right hr m0
      _ ≤ b*(r*m) := le_mul_of_one_le_left (mul_nonneg r0 m0) hb
      _ = _ := by ring
  have ek : k^2*b ≤ b*m*r := by
    have a := mul_le_mul (hr.trans hrm) hr hk m0
    linarith [mul_le_mul_of_nonneg_right a b0]
  have hh : 0 ≤ k*m + k^2*b :=
    add_nonneg (mul_nonneg hk m0) (mul_nonneg (sq_nonneg k) b0)
  apply le_of_sq_le_sq _ (mul_nonneg he r0)
  rw [sq_abs, mul_pow, hE]
  exact (hz.trans (mul_le_mul_of_nonneg_right ht hh)).trans
    (by linarith [mul_le_mul_of_nonneg_left (add_le_add eb ek) r0])

end Equitable
