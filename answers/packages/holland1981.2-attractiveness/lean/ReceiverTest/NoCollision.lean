module

public import ReceiverTest.CalibrationPositive
public import ReceiverTest.IsolateEmpty

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace Fitting

variable {k : ℕ → ℕ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)] {a : ℝ}

lemma plugin_identity {n : ℕ} (A : Digraph n) :
    pluginDiff A = pluginZ A * empiricalScale A := by
  rcases eq_or_ne (arcCount A) 0 with he|he
  · simp [pluginDiff, sampleDegree, he, emptyGain A he, Isolate.phi_zero, pluginZ]
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    simp [arcCount] at he)
  have hp := (Margins.arcCount_nonneg A).lt_of_ne he.symm
  have hv := (projectedMoments (sampleDegree A) (div_pos hp (by positivity))).2.2.2
  have hh : 0 < empiricalScale A :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hv)
  rw [plugin_ratio _ hh, div_mul_cancel₀ _ hh.ne']

def centeredLaw (P : Rows) [∀ n, IsProbabilityMeasure (P n)] (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(P n).map (fun ω => pluginDiff ω.1),inferInstance⟩

def latticeLaw (a : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(poissonMeasure (a/2).toNNReal).map (collisionShift a),inferInstance⟩

lemma left_gap
    (hw : Tendsto (fun i => centeredLaw P (k i)) atTop (𝓝 (latticeLaw a))) :
    Tendsto (fun i => (P (k i)).real {ω | pluginDiff ω.1 ≤ collisionShift a 0 - 1/2})
      atTop (𝓝 0) := by
  let t := collisionShift a 0 - 1/2
  have h₀ : (latticeLaw a : Measure ℝ) (Set.Iic t) = 0 := by
    have he : collisionShift a ⁻¹' Set.Iic t = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      change collisionShift a j ≤ collisionShift a 0 - 1/2 at hj
      simp only [collisionShift,Nat.cast_zero] at hj
      nlinarith [show 0 ≤ Real.log 2 * j by positivity]
    simp [latticeLaw,Measure.map_apply (measurable_of_countable _) measurableSet_Iic,he]
  have h₁ : (latticeLaw a : Measure ℝ) (frontier (Set.Iic t)) = 0 :=
    measure_mono_null isClosed_Iic.frontier_subset h₀
  have hu := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw h₁
  rw [h₀] at hu
  have hh := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hu
  rw [ENNReal.toReal_zero] at hh
  apply hh.congr
  intro i
  simp only [Function.comp_def,centeredLaw, ProbabilityMeasure.coe_mk, measureReal_def,
    Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
  rfl

lemma below_left (ha : 0 ≤ a) :
    ∃ t : ℝ, t * Real.sqrt (a * (8*(Real.log 2)^2)) ≤ collisionShift a 0 - 1 := by
  rcases ha.eq_or_lt with rfl|ha
  · exact ⟨0, by simp [collisionShift]⟩
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  exact ⟨(collisionShift a 0 - 1) / _,(div_mul_cancel₀ _ (by positivity)).le⟩

lemma exclude_collision (ha : 0 ≤ a) (hk : Tendsto k atTop atTop)
    (hw : Tendsto (fun i => centeredLaw P (k i)) atTop (𝓝 (latticeLaw a)))
    (hs : negligible (fun i => P (k i)) (fun _ => 1)
      (fun _ ω => empiricalScale ω.1 - Real.sqrt (a * (8*(Real.log 2)^2))))
    (hz : Tendsto (fun n => kolmogorov
      (fun t => (P n).real {ω | pluginZ ω.1 ≤ t}) normalCDF) atTop (𝓝 0)) :
    False := by
  obtain ⟨t,ht⟩ := below_left ha
  let c := Real.sqrt (a * (8*(Real.log 2)^2))
  let E := fun i => {ω : Row (k i) | 1/2*1 < |(empiricalScale ω.1-c)*t|}
  have he : Tendsto (fun i => (P (k i)).real (E i)) atTop (𝓝 0) :=
    negligible_tendsto (mult_error hs t) (1/2) (by norm_num)
  have hZ : gauss (fun i => P (k i)) (fun _ => 1) (fun _ ω => pluginZ ω.1) := by
    simpa only [gauss,one_mul,Function.comp_def] using hz.comp hk
  have hu : normalCDF t ≤ 0 + 0 := by
    apply le_of_tendsto_of_tendsto (hZ.point t) ((left_gap hw).add he)
    refine Eventually.of_forall fun i => ?_
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases hv : ω ∈ E i
    · exact Or.inr hv
    left
    have he' := (abs_le.mp (not_lt.mp (show ¬1/2*1 < |(empiricalScale ω.1-c)*t| from hv))).2
    change pluginZ ω.1 ≤ 1*t at hω
    have hn : 0 ≤ empiricalScale ω.1 := by unfold empiricalScale; positivity
    change pluginDiff ω.1 ≤ collisionShift a 0 - 1/2
    rw [plugin_identity]
    change t*c ≤ _ at ht
    linarith only [mul_le_mul_of_nonneg_right hω hn,he',ht]
  linarith only [hu, (normal_unit (t-1)).1, normal_strict (by linarith : t-1 < t)]

end Fitting
end ReceiverTest
