module

public import PivotClock.Window

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PivotClock

open Real MeasureTheory

private lemma geometric (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ range n, exp (-(j:ℝ)/a) ≤ a+1 := by
  have step : (a+1)*exp (-1/a) ≤ a := by
    rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1/a)) ha.le
    rw [mul_add,mul_div_cancel₀ _ ha.ne'] at h
    linarith
  have h : ∑ j ∈ range n, exp (-(j:ℝ)/a) ≤ (a+1)*(1-exp (-(n:ℝ)/a)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ,show -((n:ℝ)+1)/a = -(n:ℝ)/a + -1/a by ring,
        exp_add]
      linarith [mul_le_mul_of_nonneg_left step (exp_pos (-(n:ℝ)/a)).le]
  linarith [mul_pos (show 0 < a+1 by linarith) (exp_pos (-(n:ℝ)/a))]

/-- Backward windows have bounded total error. See `lem:sum`. -/
theorem sumBound (n : ℕ) (R T H B : ℕ → ℝ)
    (hr : ∀ j < n, 6 * exp (j/4) ≤ R j)
    (hw : ∀ j < n, Window (R j) j (T j) (H j) (B j)) (hh : ∀ j < n, H j ≤ 1) :
    |(∑ j ∈ range n, T j) - ∑ j ∈ range n, H j| ≤ 5 ∧ (∑ j ∈ range n, B j) ≤ 5 := by
  have bounds (j : ℕ) (hj : j ∈ range n) :
      |T j - H j| ≤ 5 * (exp (-(j:ℝ)/4)/6) ∧
      B j ≤ exp (-(j:ℝ)/3) + exp (-(j:ℝ)/4)/6 := by
    have h := mem_range.mp hj
    have r := hr j h
    have r6 : 6 ≤ R j := by
      linarith [one_le_exp_iff.mpr (show 0 ≤ (j:ℝ)/4 by positivity)]
    obtain ⟨a,b⟩ := windowBound (R j) j (T j) (H j) (B j) r6 (by positivity)
      (hw j h) (hh j h)
    have m : 1/R j ≤ exp (-(j:ℝ)/4)/6 := by
      rw [neg_div,exp_neg]
      apply (div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) (by positivity) r).trans
      apply le_of_eq
      field_simp
    constructor
    · rw [show 5/R j = 5 * (1/R j) by ring] at a
      linarith
    · linarith
  constructor
  · rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => (bounds i hi).1).trans ?_)
    rw [←mul_sum,←sum_div]
    linarith [geometric 4 (by norm_num) n]
  · apply (sum_le_sum fun i hi => (bounds i hi).2).trans
    rw [sum_add_distrib,←sum_div]
    linarith [geometric 4 (by norm_num) n, geometric 3 (by norm_num) n]

/-- The stop occurs at the prescribed clock level. See `thm:clock`. -/
theorem clock (d n : ℕ) (R T H B : ℕ → ℝ) (w h z : ℝ)
    (hd : 0 < d) (hp : 0 ≤ h) (he : h = ∑ j ∈ range n, H j)
    (hr : ∀ j < n, 6 * exp (j/4) ≤ R j)
    (hw : ∀ j < n, Window (R j) j (T j) (H j) (B j)) (hh : ∀ j < n, H j ≤ 1)
    (hb : (d : ℝ) * (1 - h / d)^(d-1) = w + ∑ j ∈ range n, B j)
    (ha : 1296 ≤ base d h) (hs : base d h = 1296 ∨ 2*w ≤ base d h)
    (hz : 0 ≤ z) (ht : z ≤ base d h) :
    base d h = 1296 ∧ 2*w > base d h ∧
    |(∑ j ∈ range n, T j) + z - log d| ≤ 1301 := by
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have e : log (base d h) = log d - h := by
    unfold base
    rw [log_mul pd.ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]
  have lo : 0 ≤ log (base d h) := log_nonneg (by linarith)
  have init := initial d h hd hp (by linarith [halfLog pd])
  obtain ⟨time,loss⟩ := sumBound n R T H B hr hw hh
  have large : 2*w > base d h := by linarith
  have exactStop := hs.resolve_right (not_le.mpr large)
  refine ⟨exactStop,large,?_⟩
  have hi := log_le_sub_one_of_pos (show 0 < base d h by linarith)
  rw [←he,abs_le] at time
  rw [abs_le]
  constructor <;> linarith

end PivotClock
