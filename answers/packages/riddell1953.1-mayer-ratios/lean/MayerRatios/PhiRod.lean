module

public import MayerRatios.Optimum
public import MayerRatios.EnergyGap

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation ShiftRoot

/-- For arbitrary interactions use the pointwise maximum to dispose of negative changes. -/
theorem strictChange {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hH : 0 < ∫ x, max (g x - f x) 0) :
    limitingRadius f (∫ x, max (g x - f x) 0) < radius g := by
  obtain ⟨hb,he⟩ := Extreme.maximum hf hg
  exact (unattained hd hf hb (fun _ => le_max_right _ _) hH he).trans_le
    (orderedBonds hd hg hb (fun _ => le_max_left _ _)).2

namespace Variation.Extreme

/-- Rods trace the comparison curve on the full activity interval. -/
lemma rod_point {f : Space 1 → ℝ} (hf : Repulsive f)
    (he : ∀ᵐ x ∂volume, f x = if |x 0| < mass f / 2 then (1:ℝ) else 0)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (radius f)) (H : ℝ) :
    ∃ w ∈ Set.Ioo (0:ℝ) 1, shiftedPoint f H y =
      radius f * responseFactor (H/mass f) w := by
  let c := mass f
  have hc : 0 < c := hf.pos
  let r := rods (c/2)
  obtain ⟨hr,hm,hrc⟩ := Optimum.rod_scale hc
  have hu : rooted f = rooted r := rooted_congr hf hr he
  have hr' : radius f = radius r := by
    change (c * growth f)⁻¹ = (mass (rods (c/2)) * growth r)⁻¹
    rw [hm,growth,growth,hu]
  have hd' : densityAbs f y = densityAbs r y := by
    rw [scaled_density,scaled_density,hu]
    congr 3
    exact hm.symm
  obtain ⟨v,hv,hD,hl⟩ := Optimum.parameter hc (hr' ▸ hy)
  have hp := hv.1
  have hv' := sub_pos.mpr hv.2
  have hR := radius_pos hf
  have hy' : y = radius f * (1-v) * Real.exp v := by
    apply Real.log_injOn_pos hy.1 (by exact mul_pos (mul_pos hR hv') (Real.exp_pos v))
    have h : c * radius f = 2 / Real.exp 1 := by rw [hr']; exact hrc
    rw [←h,Real.log_mul hc.ne' hR.ne'] at hl
    rw [Real.log_mul (mul_pos hR hv').ne' (Real.exp_pos _).ne',Real.log_mul hR.ne' hv'.ne',
      Real.log_exp]
    linarith only [hl]
  have hh : -H * densityAbs r y = -(2*(H/c)*(1-v)/v) := by
    field_simp
    linear_combination -H * hD
  refine ⟨1-v,⟨hv',sub_lt_self _ hp⟩,?_⟩
  rw [shiftedPoint,hd',hh,responseFactor,sub_sub_cancel,sub_eq_add_neg v,Real.exp_add,
    ←mul_assoc,←mul_assoc,←hy']

end Variation.Extreme

end
end MayerRatios
