module

public import ExcessClock.Critical

@[expose] public section
open Finset Filter Function Real Topology
open scoped Classical
noncomputable section

namespace ExcessClock


/-- Summable envelope for the critical time scale. See `lem:majorant`. -/
theorem majorant :
    Summable (fun j : ℕ => atom j * (j+2 : ℝ)^(1/3 : ℝ)) := by
  have h0 := (summable_nat_add_iff 2).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (5/3 : ℝ)))
  apply Summable.of_nonneg_of_le _ _ h0
  · intro j
    exact mul_nonneg (thresholds.1 j).1 (by positivity)
  intro j
  push_cast
  have ha : atom j ≤ 1/(j+2 : ℝ)^2 := by
    apply (thresholds.1 j).2.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (j+2 : ℝ)^(1/3 : ℝ))).trans_eq ?_
  rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity),
      ← Real.rpow_add (by positivity : 0 < (j+2 : ℝ)), show (1/3 : ℝ)+5/3=2 by norm_num,
      Real.rpow_two, one_mul]

lemma coeff_pos (j : ℕ) : 0 < coeff j := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff]
    positivity

lemma summand_bound (j : ℕ) :
    coeff j + 3/2 * (j+3 : ℝ) * coeff (j+1) ≤ 3/2 * (j+2 : ℝ) * coeff j := by
  rw [coeff]
  have hp := coeff_pos j
  field_simp
  nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) j)]

lemma coeff_total (n : ℕ) :
    (∑ i ∈ range n, coeff i) + 3/2 * (n+2 : ℝ) * coeff n ≤ 3 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith [summand_bound n]

/-- Absolute convergence and the critical coefficient. See `thm:series`. -/
theorem coefficientSum :
    Summable coeff ∧ HasSum (fun j => atom j * u (j+2) / 2) correction := by
  have h : Summable coeff := by
    apply summable_of_sum_range_le (c := 3) (fun j => (coeff_pos j).le)
    intro n
    refine le_trans ?_ (coeff_total n)
    have h' := coeff_pos n
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨h, (h.hasSum.mul_left (5 * u 2 / 154)).congr_fun term⟩

end ExcessClock
