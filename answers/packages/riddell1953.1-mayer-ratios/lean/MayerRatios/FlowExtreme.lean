module

public import MayerRatios.FlowExtremeDiffuse

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Variation.Extreme

variable {d : ℕ} {f g : Space d → ℝ}

lemma maximum (hf : Repulsive f) (hg : Repulsive g) :
    Repulsive (fun x => max (g x) (f x)) ∧
      mass (fun x => max (g x) (f x)) - mass f = ∫ x, max (g x - f x) 0 := by
  have hi : Integrable (fun x => max (g x) (f x)) volume := hg.integrable.sup hf.integrable
  refine ⟨⟨hg.meas.max hf.meas,hi,fun x => (hg.nonneg x).trans (le_max_left _ _),
    fun x => max_le (hg.le_one _) (hf.le_one _),fun x => by rw [hf.even,hg.even],
    hf.pos.trans_le (integral_mono hf.integrable hi fun x => le_max_right _ _)⟩,?_⟩
  rw [mass,mass,← integral_sub hi hf.integrable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← max_sub_sub_right,sub_self]

private lemma profile_lt {w v : ℝ} (hw : 0 < w) (h : w < v) (hv : v ≤ 1) :
    w * Real.exp (1-w) < v * Real.exp (1-v) := by
  have he := Real.add_one_lt_exp (sub_ne_zero.mpr h.ne)
  have h₁ : w < v * Real.exp (w-v) := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left he (hw.trans h))
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hv)]
  refine (mul_lt_mul_of_pos_right h₁ (Real.exp_pos (1-w))).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  ring_nf

private lemma profile_le {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hc : z / (2+z) * Real.exp (1 - z / (2+z)) ≤ w * Real.exp (1-w)) :
    z * (1-w) ≤ 2*w := by
  have h : z / (2+z) ≤ w := by
    by_contra! h
    exact hc.not_gt (profile_lt hw.1 h ((div_le_one (by positivity)).mpr (by linarith)))
  rw [div_le_iff₀ (by positivity)] at h
  linarith only [h]

lemma density_profile (hd : 0 < d) (hf : Repulsive f) {w : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    let y := radius f * w * Real.exp (1-w)
    y ∈ Set.Ioo 0 (radius f) ∧ mass f * densityAbs f y * (1-w) ≤ 2*w := by
  intro y
  have hr := radius_pos hf
  have hm : 0 < mass f := hf.pos
  have hg : 0 < growth f := Real.exp_pos _
  have hp : 0 < y := mul_pos (mul_pos hr hw.1) (Real.exp_pos _)
  have hw' : w * Real.exp (1-w) < 1 := by
    simpa using profile_lt hw.1 hw.2 le_rfl
  have hy : y < radius f := by
    unfold y
    rw [mul_assoc]
    exact mul_lt_of_lt_one_right hr hw'
  have eq : mass f * y * growth f = w * Real.exp (1-w) := by
    unfold y radius
    field_simp
  have hx : mass f * y < (growth f)⁻¹ := by
    rw [inv_eq_one_div,lt_div_iff₀ hg,eq]
    exact hw'
  refine ⟨⟨hp,hy⟩, profile_le (mul_pos hm (density_pos hd hf hp hy)) hw ?_⟩
  have h := (radialProfile hd hf _ (mul_pos hm hp).le hx).2
  rw [eq] at h
  rw [scaled_density,← mul_assoc]
  exact h

lemma point_le (hd : 0 < d) (hf : Repulsive f) {H : ℝ} (hH : 0 ≤ H)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (radius f)) :
    shiftedPoint f H y ≤ limitingRadius f H := by
  apply le_csSup _ (Set.mem_image_of_mem (shiftedPoint f H) hy)
  refine ⟨radius f,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hi := density_pos hd hf hx.1 hx.2
  exact (mul_le_of_le_one_right hx.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH) hi.le))).trans hx.2.le

lemma universal (hd : 0 < d) (hf : Repulsive f) {H : ℝ} (hH : 0 ≤ H)
    {w : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    radius f * w * Real.exp (1-w-2*(H/mass f)*w/(1-w)) ≤ limitingRadius f H := by
  let y := radius f * w * Real.exp (1-w)
  have hy : y ∈ Set.Ioo 0 (radius f) := (density_profile hd hf hw).1
  have hm : 0 < mass f := hf.pos
  have hc : 0 < 1-w := sub_pos.mpr hw.2
  have hb : H * densityAbs f y ≤ 2*(H/mass f)*w/(1-w) := by
    have hs : mass f * densityAbs f y * (1-w) ≤ 2*w := (density_profile hd hf hw).2
    field_simp
    linear_combination H * hs
  refine le_trans ?_ (point_le hd hf hH hy)
  rw [sub_eq_add_neg (1-w),Real.exp_add,← mul_assoc,shiftedPoint]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hy.1.le
  rw [neg_mul]
  exact neg_le_neg hb

end Variation.Extreme

/-- Universal comparison with hard rods, including changes in both directions. -/
theorem radiusChange {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (w : ℝ) (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    let H := ∫ x, max (g x - f x) 0
    radius f * w * Real.exp (1-w-2*(H/mass f)*w/(1-w)) ≤ radius g := by
  intro H
  obtain ⟨hb,he⟩ := Variation.Extreme.maximum hf hg
  have hH : 0 ≤ H := integral_nonneg (fun _ => le_max_right _ _)
  have h := addedMass hd hf hb (fun _ => le_max_right _ _)
  rw [he] at h
  exact (Variation.Extreme.universal hd hf hH hw).trans
    (h.trans (orderedBonds hd hg hb (fun _ => le_max_left _ _)).2)

end
end MayerRatios
