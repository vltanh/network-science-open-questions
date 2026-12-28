module

public import ExcessClock.Ratios

@[expose] public section
open Finset Filter Function Real Topology
open scoped Classical
noncomputable section

namespace ExcessClock


lemma atom_formula (j : ℕ) :
    atom j = ratio (j+1) * 5 / (36*(j+1 : ℝ)*(j+2 : ℝ)+5) := by
  rw [atom, ratios.2.2]
  field_simp
  ring

lemma ratio_unit (j : ℕ) : 0 < ratio (j+1) ∧ ratio (j+1) ≤ 1 := by
  induction j with
  | zero => norm_num [ratios.2.1]
  | succ j ih =>
    rw [ratios.2.2 j]
    have hp := ih.1
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_right ih.2
      (show 0 ≤ (j+1 : ℝ)*(j+2 : ℝ) by positivity)]

lemma atom_bounds (j : ℕ) : 0 ≤ atom j ∧ atom j ≤ 5 / (36*(j+1 : ℝ)*(j+2 : ℝ)) := by
  rw [atom_formula]
  obtain ⟨hp, hu⟩ := ratio_unit j
  exact ⟨by positivity, div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)⟩

lemma threshold_partial (r n : ℕ) :
    (∑ j ∈ range n, if r < j+2 then atom j else 0) = ratio r - ratio (max r (n+1)) := by
  induction n with
  | zero =>
    cases r with
    | zero => norm_num [ratios.1, ratios.2.1]
    | succ j => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split
    · rw [max_eq_right (by omega), max_eq_right (by omega), atom]
      ring
    · rw [max_eq_left (by omega), max_eq_left (by omega), add_zero]

/-- Finite threshold probabilities and the survival function. See `lem:thresholds`. -/
theorem thresholds :
    (∀ j : ℕ, 0 ≤ atom j ∧ atom j ≤ 5 / (36*(j+1 : ℝ)*(j+2 : ℝ))) ∧
    (∀ r : ℕ, HasSum (fun j : ℕ => if r < j+2 then atom j else 0) (ratio r - q)) := by
  refine ⟨atom_bounds, fun r => ?_⟩
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => ite_nonneg (atom_bounds j).1 le_rfl) _).mpr
  have h := (tendsto_add_atTop_iff_nat 1).mpr massLimit
  refine (tendsto_const_nhds (x := ratio r) |>.sub h).congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [threshold_partial, max_eq_right (by omega)]

end ExcessClock
