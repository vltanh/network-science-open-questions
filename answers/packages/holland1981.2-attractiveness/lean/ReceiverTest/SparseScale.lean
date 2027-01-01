module

public import ReceiverTest.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

def fifthRoot (n : ℕ) := (n:ℝ) ^ (1/5:ℝ)

lemma fifthRoot_power (n : ℕ) : fifthRoot n ^ 5 = (n:ℝ) := by
  unfold fifthRoot
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma fifthRoot_ge {n : ℕ} (hn : 0 < n) : 1 ≤ fifthRoot n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

lemma log_tiny (A : ℝ) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A*Real.log n ^ k/fifthRoot n < ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1/5)).tendsto_div_nhds_zero
  have hp := (h.comp tendsto_natCast_atTop_atTop).const_mul A
  rw [mul_zero] at hp
  simpa only [Function.comp_def,Real.rpow_natCast,← mul_div_assoc,fifthRoot] using
    hp.eventually (gt_mem_nhds he)

lemma negligible_error {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      900 * (1+Real.log n) * (fifthRoot n)^2 ≤ δ*Real.sqrt n := by
  filter_upwards [eventually_gt_atTop 0,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,log_tiny (4*900^2) 2 (sq_pos_of_pos hd)]
      with n hn h₁ h₂
  have hr : 0 < fifthRoot n := by linarith [fifthRoot_ge hn]
  have hl : 1 ≤ Real.log n := h₁
  have hm : 900^2 * (1+Real.log n)^2 ≤ δ^2*fifthRoot n := by
    have h := (div_lt_iff₀ hr).mp h₂
    nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  conv_rhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← fifthRoot_power n]
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ fifthRoot n ^ 4 by positivity)]

lemma sparse_scales (C K : ℝ) (hC : 1 ≤ C) (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let B := C*Real.log n ^ 10
      2 ≤ n ∧ 1 ≤ B ∧ B ≤ fifthRoot n ∧
      900 * (1+Real.log n) * (fifthRoot n)^2 ≤ δ*Real.sqrt n ∧
      (2*K+C+82)*B^3/fifthRoot n < ε := by
  filter_upwards [eventually_ge_atTop 2,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,log_tiny C 10 zero_lt_one,
    negligible_error hd,log_tiny ((2*K+C+82)*C^3) 30 he] with n hn hl h₀ h₁ h₂
  have hr : 0 < fifthRoot n := by linarith [fifthRoot_ge (show 0 < n by omega)]
  have hp : 1 ≤ Real.log n := hl
  refine ⟨hn,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hp),
    ((div_lt_one hr).mp h₀).le,h₁,?_⟩
  rwa [mul_pow,← pow_mul,← mul_assoc]

end Margins

end ReceiverTest
