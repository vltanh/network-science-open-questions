module

public import MayerRatios.SectorDefs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Peaks

abbrev Interval := Set.Icc (1:ℝ) 2

/-- Move all thresholds below the cutoff up to the cutoff. -/
def raise (h : ℝ) (t : Interval) : Interval :=
  ⟨max t.val (min 2 (1+2*h)), t.property.1.trans (le_max_left _ _),
    max_le t.property.2 (min_le_left _ _)⟩

lemma cont_raise (h : ℝ) : Continuous (raise h) :=
  (continuous_subtypeVal.max continuous_const).subtype_mk _

lemma raise_lim (t : Interval) : Tendsto (fun h => raise h t) (𝓝[>] 0) (𝓝 t) := by
  have h : Continuous (fun h => raise h t) := by unfold raise; fun_prop
  have he : raise 0 t = t := by
    apply Subtype.ext
    simp [raise,max_eq_left t.property.1]
  simpa only [he] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

lemma push_lim (σ : Laws) : Tendsto (fun h => σ.map (raise h)) (𝓝[>] 0) (𝓝 σ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have he (h : ℝ) : (∫ t, g t ∂(σ.map (raise h) : Measure Interval)) =
      ∫ t, g (raise h t) ∂(σ : Measure Interval) :=
    integral_map (cont_raise h).measurable.aemeasurable g.continuous.aestronglyMeasurable
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
  · exact Eventually.of_forall fun h => (g.continuous.comp (cont_raise h)).aestronglyMeasurable
  · exact Eventually.of_forall fun h => ae_of_all _ fun t => g.norm_coe_le_norm (raise h t)
  · exact integrable_const _
  · exact ae_of_all _ fun t => (g.continuous.tendsto t).comp (raise_lim t)

lemma far {U : Set Laws} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ h : ℝ, 0 < h ∧ h < 1/2 ∧ ∃ σ ∈ U, ∀ᵐ t ∂(σ : Measure Interval), 1+2*h ≤ t.val := by
  obtain ⟨μ,hμ⟩ := hu
  obtain ⟨h,hu',hl,hr⟩ := ((push_lim μ).eventually (ho.mem_nhds hμ) |>.and
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨h,hl,hr,μ.map (raise h),hu',?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff (cont_raise h).measurable.aemeasurable
    (measurableSet_le measurable_const measurable_subtypeVal)).mpr ?_
  exact ae_of_all _ fun t => le_max_of_le_right (le_min (by linarith) le_rfl)

end Peaks

end
end MayerRatios.Sector
