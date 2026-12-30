module

public import MayerRatios.FocalScale

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

namespace Approach

lemma tilt_converges : Converges tilt leading := by
  refine ⟨by unfold leading; fun_prop, ?_, limit_leading Slit.expansion⟩
  intro w
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ)),
    (Expansion.tendsto_divisor w).eventually_ne one_ne_zero] with p hp hd
  apply analytic_tilt_of_ne
  have hl := ofReal_ne_zero.mpr hp.ne'
  rw [← Expansion.divisor_mul hl]
  exact mul_ne_zero hl hd

lemma start_real (L : ℝ) : (tilt L (vertical 2 0)).im = 0 := by
  simp [tilt, vertical, exp_im, div_im]

lemma start_slope : (deriv leading 2).re < 0 := by
  have h := (hasDerivAt_id' (2:ℂ)).neg.cexp.add
    (((hasDerivAt_id' (2:ℂ)).const_mul (-2)).cexp)
  rw [show deriv leading 2 = _ from h.deriv]
  simp [exp_re]
  exact lt_trans (neg_neg_of_pos (Real.exp_pos _)) (by positivity)

lemma vertical_derivative {L y : ℝ} (ha : AnalyticAt ℂ (tilt L) (vertical 2 y)) :
    HasDerivAt (fun u => (tilt L (vertical 2 u)).im) (deriv (tilt L) (vertical 2 y)).re y := by
  have hv := ((hasDerivAt_id' (y:ℂ)).mul_const I).const_add ((2:ℝ):ℂ)
  have hd := ha.differentiableAt.hasDerivAt.comp (y:ℂ) hv
  simpa [Function.comp_def, vertical] using (hd.mul_const (-I)).real_of_complex

/-- A fixed initial segment has negative vertical slope for all large pressure scales. -/
lemma near_axis :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L : ℝ in atTop,
      ∀ y ∈ Set.Ioc (0:ℝ) d, (tilt L (vertical 2 y)).im < 0 := by
  have he := ((continuous_re.tendsto _).comp (tilt_converges.derivative.limit 2)).eventually
    (eventually_lt_nhds start_slope)
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp ((tilt_converges.regular 2).and he)
  have hu : Tendsto (vertical 2) (𝓝 0) (𝓝 2) := by
    have hc : Continuous (vertical 2) := by unfold vertical; fun_prop
    simpa [vertical] using hc.tendsto 0
  obtain ⟨d,hd,hv⟩ := nhds_basis_closedBall.eventually_iff.mp (hu.eventually hq)
  refine ⟨d,hd,hp.mono fun L hL => ?_⟩
  have hr (y : ℝ) (hy : y ∈ Set.Icc 0 d) :
      AnalyticAt ℂ (tilt L) (vertical 2 y) ∧ (deriv (tilt L) (vertical 2 y)).re < 0 := by
    apply h hL
    apply hv
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
    exact hy.2
  have hs : StrictAntiOn (fun y => (tilt L (vertical 2 y)).im) (Set.Icc 0 d) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y hy => (vertical_derivative (hr y hy).1).continuousAt.continuousWithinAt) ?_
    intro y hy
    obtain ⟨ha,hslope⟩ := hr y (interior_subset hy)
    rw [(vertical_derivative ha).deriv]
    exact hslope
  intro y hy
  exact (hs ⟨le_rfl,hd.le⟩ (Set.Ioc_subset_Icc_self hy) hy.1).trans_eq (start_real L)

/-- Away from the real axis the leading term has strictly negative imaginary part
up to the top, where the first correction has this sign. -/
lemma vertical_tail {d : ℝ} (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ w ∈ vertical 2 '' Set.Icc d Real.pi, (tilt L w).im < 0 := by
  apply compact_path (isCompact_Icc.image (show Continuous (vertical 2) by
    unfold vertical; fun_prop))
  rintro _ ⟨y,hy,rfl⟩
  rcases hy.2.eq_or_lt with rfl | hπ
  · filter_upwards [drop_im Slit.expansion (top_correction 2)] with p hp
    rintro ⟨u,hu,he⟩
    rw [← he] at hp ⊢
    exact hp.trans_le (right_nonpos ⟨hd.le.trans hu.1,hu.2⟩)
  have hi : (leading (vertical 2 y)).im < 0 := by
    rw [leading_im]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi (hd.trans_le hy.1) hπ))) (right_factor y)
  have h := ((continuous_im.tendsto _).comp (limit_leading Slit.expansion (vertical 2 y)))
  filter_upwards [h.eventually (eventually_lt_nhds hi)] with p hp
  exact fun _ => hp

lemma horizontal_sign :
    ∀ᶠ L : ℝ in atTop, ∀ w ∈ horizontal '' Set.Icc (Real.log 2) 2, (tilt L w).im < 0 := by
  apply compact_path (isCompact_Icc.image (show Continuous horizontal by
    unfold horizontal vertical; fun_prop))
  rintro _ ⟨x,_,rfl⟩
  filter_upwards [drop_im Slit.expansion (top_correction x)] with p hp
  rintro ⟨s,_,he⟩
  exact hp.trans_eq (he ▸ top_zero s)

end Approach

/-- The reciprocal of the activity has negative imaginary part on the approach. -/
theorem upper_approach :
    ∀ᶠ L : ℝ in atTop,
      (∀ y ∈ Set.Ioc (0:ℝ) Real.pi, (tilt L (vertical 2 y)).im < 0) ∧
      (∀ x ∈ Set.Icc (Real.log 2) 2, (tilt L (horizontal x)).im < 0) := by
  obtain ⟨d,hd,h⟩ := Approach.near_axis
  filter_upwards [h, Approach.vertical_tail hd, Approach.horizontal_sign] with L hi hv hh
  refine ⟨?_, fun x hx => hh _ ⟨x,hx,rfl⟩⟩
  intro y hy
  rcases le_total y d with hle | hge
  · exact hi y ⟨hy.1,hle⟩
  exact hv _ ⟨y,⟨hge,hy.2⟩,rfl⟩

end
end MayerRatios.Focal
