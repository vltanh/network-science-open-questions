module

public import MayerRatios.IslandImageChart

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Affine

def oneSite (p : ℝ × ℝ) : Measure Label :=
  ENNReal.ofReal p.2 • (volume.restrict (Set.Ico (0:ℝ) 1)).map (Prod.mk p)

lemma oneSite_finite (p : ℝ × ℝ) : IsFiniteMeasure (oneSite p) := by
  constructor
  rw [oneSite, smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp [Real.volume_Ico]

lemma measurable_base : Measurable base := by
  unfold base
  fun_prop

lemma measurable_spread (m : ℕ) : Measurable (spread m) := by
  unfold spread
  fun_prop

lemma oneSite_base (p : ℝ × ℝ) :
    (oneSite p).map base = ENNReal.ofReal p.2 • Measure.dirac (fun _ => p.1) := by
  rw [oneSite, Measure.map_smul _ measurable_base.aemeasurable,
    Measure.map_map measurable_base (by fun_prop)]
  change _ • (volume.restrict (Set.Ico (0:ℝ) 1)).map (fun _ => embed p.1) = _
  rw [Measure.map_const]
  simp [Real.volume_Ico]
  rfl

lemma u_pos (m : ℕ) : 0 < u m := by
  unfold u
  positivity

lemma oneSite_spread {p : ℝ × ℝ} (hp : 0 < p.2) (m : ℕ) :
    (oneSite p).map (spread m) =
      ENNReal.ofReal ((u m ^ 2)⁻¹) • volume.restrict (window (attach m p)) := by
  have h := u_pos m
  have hb : 0 < u m ^ 2 * p.2 := by positivity
  have hc : p.2 * (u m ^ 2 * p.2)⁻¹ = (u m ^ 2)⁻¹ := by field_simp
  rw [oneSite, Measure.map_smul _ (measurable_spread m).aemeasurable,
    Measure.map_map (measurable_spread m) (by fun_prop)]
  change _ • (volume.restrict (Set.Ico (0:ℝ) 1)).map
    (chart ((1+u m)*p.1) (u m ^ 2 * p.2)) = _
  rw [chart_uniform _ hb, smul_smul, ← ENNReal.ofReal_mul hp.le, hc]
  rfl

end Affine

end
end MayerRatios.Rods.Islands
