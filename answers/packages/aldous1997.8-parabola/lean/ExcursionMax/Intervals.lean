module

public import ExcursionMax.Inversion

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcursionMax



/-- A product mass lost outside an interval is bounded by a linear term. See `lem:cut`. -/
theorem cutoff (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    b^(k+1) - a^(k+1) ≤ (↑k+1) * (b-a) * b^k := by
  have hb := ha.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_left ih ha
    have hl := mul_le_mul_of_nonneg_right hab
      (show 0 ≤ ((k:ℝ)+1) * (b-a) * b^k by
        have := sub_nonneg.mpr hab
        positivity)
    rw [Nat.cast_succ, pow_succ b (k+1), pow_succ a (k+1), pow_succ b k]
    rw [pow_succ b k] at hh
    linarith

/-- Grid endpoints bracket the penalty on each cell. See `lem:cells`. -/
theorem cells (t : ℝ) (a x b : ℕ → ℝ) (k : ℕ)
    (ha : ∀ i < k, a i ≤ x i) (hb : ∀ i < k, x i ≤ b i) :
    Real.exp (-F t (∑ i ∈ range k, b i)) ≤ Real.exp (-F t (∑ i ∈ range k, x i)) ∧
    Real.exp (-F t (∑ i ∈ range k, x i)) ≤ Real.exp (-F t (∑ i ∈ range k, a i)) := by
  constructor
  · exact Real.exp_le_exp.mpr (neg_le_neg (monotonicity t _ _
      (sum_le_sum fun i hi => hb i (mem_range.mp hi))))
  · exact Real.exp_le_exp.mpr (neg_le_neg (monotonicity t _ _
      (sum_le_sum fun i hi => ha i (mem_range.mp hi))))

end ExcursionMax
