module

public import MayerRatios.SmoothPeaks
public import MayerRatios.SmoothPair
public import MayerRatios.SmoothAverage

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
open Peaks Tilt

/-- With the peaks added, the limiting transform is balanced on each range of
frequencies growing linearly in the tilt. -/
theorem balancedDensity {u v : Jets} (hu : Density u) (hv : Density v)
    {h : ℝ} (hh : 0 < h) (hw : h < 1/2) (hd : Located u (1+2*h) 2) :
    Balanced h (fun X => measure (addPair u v h X)) := by
  intro C hC δ hδ
  have he := (converge_error hh C).eventually_lt_const (lt_min one_pos (half_pos hδ))
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (1+C),he,
    (nearDensity hu hv hh hw).2] with X hx hx' hx'' hpair
  have hx₀ : 0 < X := by linarith
  have hl : 1/X^2 ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨ha,ha'⟩ := rescaled hv (by linarith : 1 ≤ 1+h) (pow_pos hx₀ 2) (by linarith)
  obtain ⟨hb,hb'⟩ := rescaled hv le_rfl (pow_pos hx₀ 2) (by linarith)
  intro w hj hk
  have h := peaks_error hu hd ha hb ha' hb' hh hC hx' (w := 0) le_rfl (by
    rw [norm_zero]; positivity)
  rw [Barrier.Over.D_zero] at h
  rw [normalized_tilt hu ha hb (kernelAverage hpair)]
  exact (divide (lt_min_iff.mp hx'').1 (peaks_error hu hd ha hb ha' hb' hh hC hx' hj hk)
    h (limit_bound hh hj)).trans_lt (by linarith only [(lt_min_iff.mp hx'').2])

end
end MayerRatios.Sector.Smooth
