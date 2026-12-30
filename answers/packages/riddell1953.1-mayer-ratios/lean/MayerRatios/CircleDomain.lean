module

public import MayerRatios.CircleRadial
public import MayerRatios.Ghost

@[expose] public section

namespace MayerRatios.Continuation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

def domain : Set ℂ := {z : ℂ | ‖z‖ < 1 + (1-z.re/‖z‖)/2^35}

lemma disc {z : ℂ} (hz : ‖z‖ < 1) : z ∈ domain := by
  have h : z.re / ‖z‖ ≤ 1 := by
    by_cases he : z = 0
    · simp [he]
    exact (div_le_one (norm_pos_iff.mpr he)).mpr (Complex.re_le_norm _)
  exact hz.trans_le (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) (by norm_num)))

lemma domain_open : IsOpen domain := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z = 0
  · subst z
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with y hy
    exact disc (by simpa using hy)
  have hr : ContinuousAt (fun y : ℂ => 1 + (1-y.re/‖y‖)/2^35) z := by
    fun_prop (disch := exact norm_ne_zero_iff.mpr h)
  exact (continuous_norm.continuousAt.eventually_lt hr hz)

lemma domain_star (z : ℂ) (hz : z ∈ domain) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (s:ℂ)*z ∈ domain := by
  rcases hs.1.eq_or_lt with h|h
  · rw [←h,Complex.ofReal_zero,zero_mul]
    exact disc (by simp)
  change ‖(s:ℂ)*z‖ < 1 + (1-((s:ℂ)*z).re/‖(s:ℂ)*z‖)/2^35
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le,Complex.re_ofReal_mul,
    mul_div_mul_left _ _ h.ne']
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hz

lemma mapped {R : ℝ} (hR : 0 < R) (z : ℂ)
    (hz : ‖z‖ < R * (1 + (1+z.re/‖z‖)/2^35)) : -z/(R:ℂ) ∈ domain := by
  change ‖-z/(R:ℂ)‖ < 1 + (1-(-z/(R:ℂ)).re/‖-z/(R:ℂ)‖)/2^35
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hR.le,
    Complex.div_ofReal_re,Complex.neg_re,div_div_div_cancel_right₀ hR.ne',
    neg_div,sub_neg_eq_add]
  exact (div_lt_iff₀' hR).mpr hz

end
end MayerRatios.Continuation
