module

public import FringeLaw.Kernel

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace FringeLaw

/-- Credit is the discounted value of the next child and all later children. See `lem:credit`. -/
theorem creditRule (k : ℕ) :
    rate k * (1 + credit (k + 1) - credit k) = credit k := by
  cases k with
  | zero => norm_num [rate, credit, level]
  | succ n =>
    have hp := level_pos n
    rw [rate, credit, credit, level_add, Nat.cast_succ]
    field_simp
    ring

lemma discount_step (j : ℕ) :
    discount (j+1) * (1 + credit (j+1)) = discount j * credit j := by
  have hp := rate_pos j
  have he : rate j * (1 + credit (j+1)) = credit j * (1 + rate j) := by
    linarith [creditRule j]
  rw [discount, prod_range_succ, mul_assoc, div_mul_eq_mul_div, he,
      mul_div_cancel_right₀ _ (show 1 + rate j ≠ 0 by positivity)]
  rfl

lemma credit_remainder (k : ℕ) :
    discount k * credit k = 1 / (4 * level k) := by
  induction k with
  | zero => norm_num [credit, discount, level]
  | succ n ih =>
    have hp := level_pos n
    have hn := level_pos (n+1)
    have he := discount_step n
    rw [ih, credit] at he
    have h' : discount (n+1) * (((n : ℝ)+1) * level (n+1)) = 1 / (4 * level n) := by
      rw [level_add]
      convert he using 2
      field_simp
      ring
    rw [credit]
    field_simp at h' ⊢
    linarith

/-- The discounted child counts telescope at every finite horizon. See `lem:discount`. -/
theorem childSum (m : ℕ) :
    ∑ j ∈ range m, discount (j + 1) = 1 / 4 - 1 / (4 * level m) := by
  induction m with
  | zero => norm_num [level]
  | succ n ih =>
    rw [sum_range_succ, ih]
    linarith [credit_remainder n, credit_remainder (n+1), discount_step n]

/-- The total discounted reproduction is one quarter. See `thm:defective`. -/
theorem defective : HasSum (fun j : ℕ => discount (j + 1)) (1 / 4) := by
  have hn : ∀ j, 0 ≤ discount (j+1) := by
    intro j
    apply prod_nonneg
    intro i _
    have := rate_pos i
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp_rw [childSum]
  have hh : Tendsto (fun k => 4 * level k) atTop atTop := by
    apply tendsto_atTop_mono _ level_top
    intro k
    linarith [level_pos k]
  have ht : Tendsto (fun k => 1 / (4 * level k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh
  simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub ht

end FringeLaw
