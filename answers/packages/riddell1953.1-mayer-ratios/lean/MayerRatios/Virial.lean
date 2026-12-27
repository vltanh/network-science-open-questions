module

public import MayerRatios.Secants
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Tail estimates in packing-fraction units from finite inputs. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem packing_floor :
    0.74048048 ≤ Real.pi / (3 * Real.sqrt 2) := by
  have hs : Real.sqrt 2 < 1.414213563 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_d20]

private theorem log_thirty_seven : 1 + 3 * Real.log 37 - 0.779 < 11.05376 := by
  have hl : Real.log (37 / 36) ≤ 0.0274 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hmul : Real.log 37 = Real.log (37 / 36) + 2 * Real.log 2 + 2 * Real.log 3 := by
    conv_lhs => rw [show (37 : ℝ) = (37 / 36) * 2 ^ 2 * 3 ^ 2 by norm_num]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private theorem scaled_floor {B : ℕ → ℝ} (j : ℕ) {y : ℝ} (h : y ≤ B (j + 1)) (hy : 0 ≤ y) :
    y * 0.74048048 ^ j ≤ scaled B j :=
  mul_le_mul h (pow_le_pow_left₀ (by norm_num) packing_floor _) (by positivity) (hy.trans h)

private theorem correction_head {B : ℕ → ℝ} (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3)
    (h₄ : 18.364 ≤ B 4) (h₅ : 4 ^ 4 * 0.1096 ≤ B 5) (h₆ : 4 ^ 5 * 0.01 ≤ B 6) :
    3.90360 < ∑ i ∈ Finset.range 5, correction B i := by
  norm_num [Finset.sum_range_succ, correction]
  linarith only [scaled_floor 1 h₂ (by norm_num), scaled_floor 2 h₃ (by norm_num),
    scaled_floor 3 h₄ (by norm_num), scaled_floor 4 h₅ (by norm_num),
    scaled_floor 5 h₆ (by norm_num)]

private theorem probe_head {B : ℕ → ℝ} (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3)
    (h₄ : 18.364 ≤ B 4) (h₅ : 4 ^ 4 * 0.1096 ≤ B 5)
    (h₆ : 39 ≤ B 6) (h₇ : 52 ≤ B 7) (h₈ : 55 ≤ B 8) :
    11.07750 < ∑ i ∈ Finset.range 7, probe B i := by
  norm_num [Finset.sum_range_succ, probe]
  linarith only [scaled_floor 1 h₂ (by norm_num), scaled_floor 2 h₃ (by norm_num),
    scaled_floor 3 h₄ (by norm_num), scaled_floor 4 h₅ (by norm_num),
    scaled_floor 5 h₆ (by norm_num), scaled_floor 6 h₇ (by norm_num),
    scaled_floor 7 h₈ (by norm_num)]

/-- A supporting line to the polynomial part of the entropy estimate
controls the deficit even if the tested density has yet to be reached. -/
theorem entropy_tangent {x y T h D K L C : ℝ}
    (hy : 0 < y) (hx : y ≤ x) (hd : 0 ≤ D)
    (bound : x * (T + h) ≤ y * (T + 1 - Real.log y - L + D))
    (line : x * K + (y - x) * C ≤ y * L)
    (slope : Real.log x + C ≤ T) :
    h + Real.log x + K - 1 ≤ D := by
  have hp : 0 < x := hy.trans_le hx
  have hl : y * (Real.log x - Real.log y) ≤ x - y := by
    rw [← Real.log_div hp.ne' hy.ne']
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos hp hy)) hy.le
    rw [mul_sub, mul_div_cancel₀ _ hy.ne', mul_one] at hh
    exact hh
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [bound, line, hl, mul_nonneg (sub_nonneg.mpr hx) hd,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr slope)]

private theorem signed_tail {f : ℕ → ℝ} {L : ℝ} (k : ℕ)
    (h : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop (𝓝 L)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, -f (k + i)) atTop
      (𝓝 ((∑ i ∈ Finset.range k, f i) - L)) := by
  refine ((h.comp (tendsto_add_atTop_nat k)).const_sub _).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Nat.add_comm n k, Finset.sum_range_add, Finset.sum_neg_distrib]
  ring

/-- A lower bound on the negative of the ordered correction tail.
The limit is taken in increasing index order. -/
theorem deficit_tail {B : ℕ → ℝ} {L : ℝ}
    (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3) (h₄ : 18.364 ≤ B 4)
    (h₅ : 4 ^ 4 * 0.1096 ≤ B 5) (h₆ : 4 ^ 5 * 0.01 ≤ B 6)
    (series : Tendsto (fun n => ∑ i ∈ Finset.range n, correction B i) atTop (𝓝 L))
    (entropy : L ≤ 1 - 0.779 + 3 * Real.log 3) :
    ∃ T : ℝ, 0.386 < T ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, -correction B (5 + i)) atTop (𝓝 T) := by
  refine ⟨_, ?_, signed_tail 5 series⟩
  linarith [correction_head h₂ h₃ h₄ h₅ h₆, Real.log_three_lt_d9]

/-- The negative part at density fraction (36/37)³, under explicit
numerical hypotheses on the sixth, seventh and eighth coefficients. -/
theorem negative_tail {B : ℕ → ℝ} {L T : ℝ}
    (h₂ : 4 ≤ B 2) (h₃ : 10 ≤ B 3) (h₄ : 18.364 ≤ B 4) (h₅ : 4 ^ 4 * 0.1096 ≤ B 5)
    (h₆ : 39 ≤ B 6) (h₇ : 52 ≤ B 7) (h₈ : 55 ≤ B 8)
    (series : Tendsto (fun n => ∑ i ∈ Finset.range n, probe B i) atTop (𝓝 L))
    (entropy : L ≤ 1 + 3 * Real.log 37 - 0.779)
    (negative : Tendsto (fun n => ∑ i ∈ Finset.range n, max 0 (-probe B (7 + i)))
      atTop (𝓝 T)) :
    0.020 < T := by
  have h := le_of_tendsto_of_tendsto' (signed_tail 7 series) negative
    (fun _ => Finset.sum_le_sum (fun _ _ => le_max_right _ _))
  linarith [probe_head h₂ h₃ h₄ h₅ h₆ h₇ h₈, log_thirty_seven]

end

end MayerRatios
