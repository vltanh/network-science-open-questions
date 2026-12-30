module

public import MayerRatios.ShoreScenePairs
public import MayerRatios.ShoreFieldBase

@[expose] public section

namespace MayerRatios.Shore.Process

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f h : Space d → ℝ} {t : ℝ}

lemma measurable_mk (d n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun m => Fin m → Space d) n) :=
  Measurable.of_le_map (iInf_le (fun n : ℕ =>
    MeasurableSpace.map (@Sigma.mk ℕ (fun m => Fin m → Space d) n) inferInstance) n)

lemma measurable_sections {E : Type} [MeasurableSpace E] {U : Scene d → E}
    (hu : ∀ n, Measurable (fun Y : Fin n → Space d => U ⟨n,Y⟩)) : Measurable U := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun n => hu n hs

lemma singleton_scene (d : ℕ) : MeasurableSingletonClass (Scene d) := by
  constructor
  intro A
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((@Sigma.mk ℕ (fun m => Fin m → Space d) n) ⁻¹' {A})
  apply Set.Subsingleton.measurableSet
  intro x hx y hy
  change Sigma.mk n x = A at hx
  change Sigma.mk n y = A at hy
  exact eq_of_heq (Sigma.mk.inj (hx.trans hy.symm)).2

def scale (t : ℝ) (n : ℕ) := t^n / n.factorial

lemma scale_nonneg (ht : 0 ≤ t) (n : ℕ) : 0 ≤ scale t n := by
  unfold scale
  positivity

def layer (f h : Space d → ℝ) (t : ℝ) (n : ℕ) : Measure (Scene d) :=
  Measure.map (Sigma.mk n) ((volume : Measure (Fin n → Space d)).withDensity
    fun Y => ENNReal.ofReal (scale t n * weighted f h Y))

lemma layer_mass (hf : Repulsive f) (hh : Field h) (ht : 0 ≤ t) (n : ℕ) :
    layer f h t n Set.univ = ENNReal.ofReal (t^n * Fields.coeff f h n) := by
  rw [layer, Measure.map_apply (measurable_mk d n) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((Fields.weighted_int hf hh n).const_mul (scale t n))
      (Eventually.of_forall fun Y => mul_nonneg (scale_nonneg ht n) (Fields.weighted_nonneg hf hh Y)),
    integral_const_mul, Fields.coeff, scale]
  congr 1
  ring

lemma total_finite (hf : Repulsive f) (hh : Field h) (ht : 0 ≤ t) :
    IsFiniteMeasure (ensemble f h t) := by
  have hs : Summable (fun n => t^n * Fields.coeff f h n) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg ht _) (Fields.coeff_range hf hh n).1)
      (fun n => ?_) (Real.summable_pow_div_factorial (t * ∫ x, h x))
    rw [mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Fields.coeff_range hf hh n).2 (pow_nonneg ht _)
  constructor
  change Measure.sum (layer f h t) Set.univ < ⊤
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [layer_mass hf hh ht]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (pow_nonneg ht _) (Fields.coeff_range hf hh n).1) hs]
  exact ENNReal.ofReal_lt_top

lemma empty_law (hf : Repulsive f) (hh : Field h) :
    ensemble f h 0 = Measure.dirac ⟨0,Fin.elim0⟩ := by
  have h₀ : layer f h 0 0 = Measure.dirac ⟨0,Fin.elim0⟩ := by
    have hz := layer_mass hf hh (le_refl 0) 0
    rw [Fields.coeff_zero,pow_zero,one_mul,ENNReal.ofReal_one] at hz
    rw [layer, Measure.map_apply (measurable_mk d 0) MeasurableSet.univ,
      Set.preimage_univ] at hz
    have hm : (@Sigma.mk ℕ (fun m => Fin m → Space d) 0) = fun _ => ⟨0,Fin.elim0⟩ :=
      funext fun Y => congrArg (@Sigma.mk ℕ (fun m => Fin m → Space d) 0) (Subsingleton.elim Y Fin.elim0)
    rw [layer, hm, Measure.map_const, hz, one_smul]
  have hn (n : ℕ) (hn : n ≠ 0) : layer f h 0 n = 0 := by
    have hz : (fun Y : Fin n → Space d =>
        ENNReal.ofReal (scale 0 n * weighted f h Y)) = 0 := by
      funext Y
      simp [scale, zero_pow hn]
    rw [layer, hz, withDensity_zero, Measure.map_zero]
  change Measure.sum (layer f h 0) = _
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single 0, h₀]
  exact fun n h => by rw [hn n h]; rfl

end
end MayerRatios.Shore.Process
