module

public import MayerRatios.RodsConvexDefs
public import MayerRatios.ThresholdLawGap

@[expose] public section

namespace MayerRatios.Rods.Atomic

open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

variable {τ : Measure ℝ} {n : ℕ}

def gap (τ : Measure ℝ) (x y : Axis) := 1 - thresholdGas τ (x-y)

def tilt (τ : Measure ℝ) (x : Axis) (μ : Measure Axis) :=
  μ.withDensity fun y => ENNReal.ofReal (gap τ x y)

def extend (x : Axis) (b : ℝ) (μ : Measure Axis) :=
  ENNReal.ofReal b • Measure.dirac x + μ

lemma extend_finite (x : Axis) (b : ℝ) (μ : Measure Axis) [IsFiniteMeasure μ] :
    IsFiniteMeasure (extend x b μ) := by
  refine ⟨?_⟩
  rw [extend,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,measure_lt_top _ _⟩

lemma gap_nonneg (τ : Measure ℝ) (x y : Axis) : 0 ≤ gap τ x y := by
  rw [gap,thresholdGas,sub_sub_cancel]
  exact measureReal_nonneg

lemma gap_meas (ht : Thresholds 1 τ) (x : Axis) : Measurable (gap τ x) :=
  measurable_const.sub ((Threshold.nearest_threshold ht).meas.comp
    (measurable_const.sub measurable_id))

lemma gap_int (ht : Thresholds 1 τ) (x : Axis) (μ : Measure Axis) [IsFiniteMeasure μ] :
    Integrable (gap τ x) μ := by
  refine (integrable_const (1:ℝ)).mono' (gap_meas ht x).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (gap_nonneg _ _ _)]
  exact sub_le_self _ ((Threshold.nearest_threshold ht).nonneg _)

lemma tilt_finite (ht : Thresholds 1 τ) (x : Axis) (μ : Measure Axis) [IsFiniteMeasure μ] :
    IsFiniteMeasure (tilt τ x μ) :=
  isFiniteMeasure_withDensity_ofReal (gap_int ht x μ).hasFiniteIntegral

/-- A particle at x gives zero weight to every further occurrence of that position. -/
lemma tilt_extend (ht : Thresholds 1 τ) (x : Axis) (b : ℝ) (μ : Measure Axis) :
    tilt τ x (extend x b μ) = tilt τ x μ := by
  have h : gap τ x x = 0 := by rw [gap,sub_self,(Threshold.nearest_threshold ht).core,sub_self]
  simp [tilt,extend,withDensity_add_measure,withDensity_smul_measure,dirac_withDensity,h]

lemma tilt_product (ht : Thresholds 1 τ) (x : Axis) (M : Fin n → Measure Axis)
    [∀ i, IsFiniteMeasure (M i)] :
    (Measure.pi fun i => tilt τ x (M i)) =
      (Measure.pi M).withDensity fun Y => ENNReal.ofReal (∏ i, gap τ x (Y i)) := by
  let : ∀ i, IsFiniteMeasure (tilt τ x (M i)) := fun i => tilt_finite ht x (M i)
  apply Measure.pi_eq
  intro s hs
  have hi (i) : Integrable (gap τ x) ((M i).restrict (s i)) := (gap_int ht x (M i)).restrict
  have hp := Integrable.fintype_prod (f := fun _ => gap τ x) hi
  have h₁ (Y : Fin n → Axis) : 0 ≤ ∏ i, gap τ x (Y i) := prod_nonneg fun _ _ => gap_nonneg _ _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp (.of_forall h₁),
    integral_fintype_prod_eq_prod (fun _ => gap τ x),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gap_nonneg τ x))]
  refine prod_congr rfl fun i _ => ?_
  rw [tilt,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall (gap_nonneg τ x))

lemma tilt_integral (ht : Thresholds 1 τ) (x : Axis) (M : Fin n → Measure Axis)
    [∀ i, IsFiniteMeasure (M i)] (F : (Fin n → Axis) → ℝ) :
    (∫ Y, F Y ∂Measure.pi fun i => tilt τ x (M i)) =
      ∫ Y, (∏ i, gap τ x (Y i)) * F Y ∂Measure.pi M := by
  have hm : Measurable (fun Y : Fin n → Axis => ENNReal.ofReal (∏ i, gap τ x (Y i))) :=
    (Finset.measurable_prod _ fun i _ => (gap_meas ht x).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [tilt_product ht,integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (prod_nonneg fun _ _ => gap_nonneg _ _ _),smul_eq_mul]

end
end MayerRatios.Rods.Atomic
