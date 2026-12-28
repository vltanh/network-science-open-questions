module

public import KernelParity.Examples
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity

lemma scaled (r : ℕ) {z : ℚ} (hz : z ≠ 1) :
    (1-z)^r * series r z =
    ∑ n ∈ range (2*r+1), mass r n * (z / (1-z))^n := by
  have h : (1-z : ℚ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [series,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [pow_add,div_pow]
  field_simp

lemma reverse_order {r : ℕ} (hr : 0 < r) (u : ℚ) :
    (∑ n ∈ range (2*r), highMass r n * u^n) =
      ∑ d ∈ range (2*r-1), s r d * u^(2*r-1-d) := by
  let f := fun n => highMass r n * u^n
  calc
    _ = ∑ n ∈ range ((2*r-1)+1), f n := by rw [show 2*r-1+1 = 2*r by omega]
    _ = ∑ n ∈ range (2*r-1), f (n+1) := by
      rw [sum_range_succ']
      simp [f,high_zero]
    _ = _ := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun d hd => ?_
      rw [mem_range] at hd
      rw [show (2*r-1)-1-d+1 = 2*r-1-d by omega]
      rfl

/-- The kernel substitution gives the proposed form for every positive excess. See `thm:shape`. -/
theorem shape {r : ℕ} (hr : 0 < r) {z : ℚ} (hz : z ≠ 1) :
    series r z = ∑ d ∈ range (2*r-1),
      s r d * z^(2*r-1-d) / (1-z)^(3*r-d) := by
  have h : (1-z : ℚ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  apply mul_left_cancel₀ (pow_ne_zero r h)
  rw [scaled r hz,factor hr,reverse_order hr,mul_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [show 3*r-d = r+(2*r-1-d)+1 by omega,pow_succ,pow_add,div_pow]
  field_simp
  ring

end KernelParity
