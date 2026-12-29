module

public import Posterior.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Posterior

variable {V : Type}

theorem output_pos {X Y : Type} [Fintype X] [Nonempty X] {a : X → ℝ}
    {p : X → Y → ℝ} (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (y : Y) :
    0 < output a p y :=
  sum_pos (fun x _ ↦ mul_pos (ha x) (hp x y)) univ_nonempty

private theorem pointwise (a p q u v : ℝ) (ha : 0 < a) (hp : 0 < p)
    (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) :
    a * (q * (Real.log p - Real.log u)) - a * (q * (Real.log q - Real.log v)) ≤
    a * p * (v / u) - a * q := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < p * v / (q * u) by positivity))
    (mul_pos ha hq).le
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hp.ne' hv.ne',
    Real.log_mul hq.ne' hu.ne',
    show a * q * (p * v / (q * u) - 1) = a * p * (v / u) - a * q by field_simp] at h
  linarith

/-- Bound the expected log score of a different channel. See `lem:score`. -/
theorem properScore {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y) :
    average a q (score a p) ≤ info a q := by
  unfold info average
  simp only [mul_sum]
  rw [sum_comm, sum_comm (γ := X)]
  refine sum_le_sum fun y _ ↦ ?_
  have h := output_pos ha hp y
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x, (a x * p x y * (output a q y / output a p y) - a x * q x y) :=
      sum_le_sum fun x _ ↦ pointwise _ _ _ _ _ (ha x) (hp x y) (hq x y) h (output_pos ha hq y)
    _ = 0 := by
      rw [sum_sub_distrib, ← sum_mul]
      change output a p y * (output a q y / output a p y) - output a q y = 0
      field_simp
      ring

end Posterior
