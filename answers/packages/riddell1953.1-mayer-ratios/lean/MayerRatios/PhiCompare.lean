module

public import MayerRatios.PhiRod

@[expose] public section

namespace MayerRatios.Variation.Extreme

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Strictness transfers from the normalized radial profile to the physical density. -/
lemma strict_point {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) {w : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ x : ℝ, 0 < x → x < (growth f)⁻¹ →
      let z := x * stepSeries (rooted f) x
      let v := z / (2+z)
      v * Real.exp (1-v) < x * growth f) :
    radius f * responseFactor (H/mass f) w < limitingRadius f H := by
  let y := radius f * w * Real.exp (1-w)
  obtain ⟨hy,hl⟩ := density_profile hd hf hw
  change y ∈ Set.Ioo 0 (radius f) at hy
  change mass f * densityAbs f y * (1-w) ≤ 2*w at hl
  have hm : 0 < mass f := hf.pos
  have hg : 0 < growth f := Real.exp_pos _
  have hc := sub_pos.mpr hw.2
  have he : mass f * y * growth f = w * Real.exp (1-w) := by
    unfold y radius
    field_simp
  have hx : mass f * y < (growth f)⁻¹ := by
    rw [inv_eq_one_div,lt_div_iff₀ hg,he]
    simpa using profile_lt hw.1 hw.2 le_rfl
  have hlt : mass f * densityAbs f y * (1-w) < 2*w := by
    refine lt_of_le_of_ne hl ?_
    intro h
    have hD := density_pos hd hf hy.1 hy.2
    have eq : mass f * densityAbs f y / (2+mass f * densityAbs f y) = w := by
      rw [div_eq_iff (by positivity)]
      linarith only [h]
    have hh := hs _ (mul_pos hm hy.1) hx
    dsimp only at hh
    rw [scaled_density,←mul_assoc] at eq
    rw [eq,he] at hh
    exact lt_irrefl _ hh
  have hb : H * densityAbs f y < 2*(H/mass f)*w/(1-w) := by
    field_simp
    linear_combination hlt
  refine lt_of_lt_of_le ?_ (point_le hd hf hH.le hy)
  rw [responseFactor,← mul_assoc,sub_eq_add_neg (1-w),Real.exp_add,← mul_assoc,shiftedPoint]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hy.1
  rw [neg_mul]
  exact neg_lt_neg hb

end
end MayerRatios.Variation.Extreme
