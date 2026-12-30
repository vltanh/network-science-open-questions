module

public import MayerRatios.SectorWeakShift

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Peaks

variable {h : ℝ}

def left : Interval := ⟨1,le_rfl,by norm_num⟩

def tiny (h X : ℝ) := Real.exp (-(h/2)*X)

lemma tiny_pos (h X : ℝ) : 0 < tiny h X := Real.exp_pos _

lemma tiny_limit (hh : 0 < h) : Tendsto (tiny h) atTop (𝓝 0) := by
  have h' := tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop (half_pos hh))
  unfold tiny
  simpa only [Function.comp_def,id,neg_mul] using Real.tendsto_exp_atBot.comp h'

def total (h X : ℝ) := 1 + tiny h X + tiny (3*h) X

lemma total_pos (h X : ℝ) : 0 < total h X :=
  add_pos (add_pos one_pos (tiny_pos _ _)) (tiny_pos _ _)

/-- Give the thresholds at one and b equal weight under the tilt at X when b = 1+h. -/
def pair (σ : Laws) (b : Interval) (h X : ℝ) : Laws :=
  ⟨ENNReal.ofReal (total h X)⁻¹ • ((σ : Measure Interval) +
    ENNReal.ofReal (tiny h X) • Measure.dirac b +
    ENNReal.ofReal (tiny (3*h) X) • Measure.dirac left), ⟨by
    simp only [smul_apply,add_apply,smul_eq_mul,measure_univ,mul_one]
    have ha := (tiny_pos h X).le
    have hb := (tiny_pos (3*h) X).le
    have hc : ENNReal.ofReal (total h X) =
        1 + ENNReal.ofReal (tiny h X) + ENNReal.ofReal (tiny (3*h) X) := by
      rw [total,ENNReal.ofReal_add (add_nonneg zero_le_one ha) hb,
        ENNReal.ofReal_add zero_le_one ha, ENNReal.ofReal_one]
    rw [← hc,← ENNReal.ofReal_mul (inv_nonneg.mpr (total_pos h X).le),
      inv_mul_cancel₀ (total_pos h X).ne',ENNReal.ofReal_one]⟩⟩

lemma atom (σ : Laws) (b : Interval) (h X : ℝ) : 0 < law (pair σ b h X) {1} := by
  rw [law,Measure.map_apply measurable_subtypeVal (measurableSet_singleton _)]
  simp only [pair,ProbabilityMeasure.coe_mk,smul_apply,smul_eq_mul,add_apply]
  refine pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (total_pos h X))).ne' (ne_of_gt ?_))
  refine lt_of_lt_of_le ?_ le_add_self
  rw [Measure.dirac_apply_of_mem (show left ∈ (Subtype.val ⁻¹' ({1} : Set ℝ)) from rfl),mul_one]
  exact ENNReal.ofReal_pos.mpr (tiny_pos _ _)

lemma pair_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (σ : Laws) (b : Interval) (h X : ℝ) {g : Interval → E} (hg : Continuous g) :
    (∫ t, g t ∂(pair σ b h X : Measure Interval)) =
      (total h X)⁻¹ • ((∫ t, g t ∂(σ : Measure Interval)) +
        tiny h X • g b + tiny (3*h) X • g left) := by
  have hi : Integrable g (σ : Measure Interval) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' (x : Interval) (y : ℝ) : Integrable g (ENNReal.ofReal y • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [pair,ProbabilityMeasure.coe_mk,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (total_pos h X).le),
    integral_add_measure (hi.add_measure (hi' _ _)) (hi' _ _),
    integral_add_measure hi (hi' _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (tiny_pos _ _).le,
    ENNReal.toReal_ofReal (tiny_pos _ _).le]

lemma pair_limit (σ : Laws) (b : Interval) (hh : 0 < h) :
    Tendsto (pair σ b h) atTop (𝓝 σ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp_rw [pair_integral σ b h _ g.continuous,smul_eq_mul]
  have ha := tiny_limit hh
  have hb := tiny_limit (show 0 < 3*h by positivity)
  have ht : Tendsto (total h) atTop (𝓝 1) := by
    simpa only [add_zero] using! ((ha.const_add 1).add hb)
  simpa only [zero_mul,add_zero,inv_one,one_mul] using
    (ht.inv₀ one_ne_zero).mul (((ha.mul_const (g b)).const_add
      (∫ t, g t ∂(σ : Measure Interval))).add (hb.mul_const (g left)))

end Peaks

end
end MayerRatios.Sector
