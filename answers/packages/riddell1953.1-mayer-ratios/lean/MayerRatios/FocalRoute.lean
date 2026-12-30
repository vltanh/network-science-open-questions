module

public import MayerRatios.FocalTop
public import MayerRatios.FocalRoot

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

private lemma short_start {b x : ℝ} (hb : 3 ≤ b) (hx : 0 < x) :
    ∃ e : ℝ, 0 < e ∧ 3*e ≤ Real.pi ∧ ∀ y ∈ Set.Icc (0:ℝ) e,
      factor b (vertical x y) ≠ 0 ∧ 0 < (deriv (change b) (vertical x y)).re := by
  have hn : factor b (x:ℂ) ≠ 0 := by
    rw [factor_real, ofReal_ne_zero]
    exact (shell_pos hb hx.le).ne'
  have ha : AnalyticAt ℂ (change b) (x:ℂ) := analyticAt_id.div (analytic_factor _ _) hn
  have hv : Tendsto (vertical x) (𝓝 0) (𝓝 (x:ℂ)) := by
    have h : Continuous (vertical x) := by unfold vertical; fun_prop
    simpa [vertical] using h.tendsto 0
  have h₁ := (analytic_factor b x).continuousAt.eventually_ne hn
  have h₂ := ((continuous_re.tendsto _).comp ha.deriv.continuousAt).eventually
    (eventually_gt_nhds (shell_slope hb hx.le))
  obtain ⟨r, hr, hi⟩ := nhds_basis_closedBall.eventually_iff.mp (hv.eventually (h₁.and h₂))
  refine ⟨min r (Real.pi / 3), lt_min hr (by positivity), by linarith [min_le_right r (Real.pi/3)], fun y hy => hi ?_⟩
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
  exact hy.2.trans (min_le_left _ _)

theorem hard_route :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ x e K c, Route b x e K c := by
  apply whole_interval
  filter_upwards [eventually_gt_atTop (2:ℝ), upper_approach, simple_tilt] with L hL h ht
  have hb := (opening_range hL).1
  have hx : 0 < start L := by unfold start; linarith
  have hv : Continuous (vertical 2) := by unfold vertical; fun_prop
  have hh : Continuous horizontal := by unfold horizontal vertical; fun_prop
  have hf : Continuous (focus L) := by unfold focus; fun_prop
  have hp : Continuous (point L) := by unfold point; fun_prop
  obtain ⟨v, hz, hd, hs⟩ := ht
  have hm := hs v (right_mem_segment ℝ _ _)
  have hc := map_critical hL hm.2 (tilt_ne (.inl hm.1)) hz hd
  obtain ⟨e, he, he', he''⟩ := short_start hb hx
  let S := vertical 2 '' Set.Icc (3*e) Real.pi ∪ horizontal '' Set.Icc (Real.log 2) 2 ∪
    focus L '' segment ℝ 0 v
  have hu (w : ℂ) (hw : w ∈ S) : (tilt L w).im < 0 := by
    rcases hw with ((⟨y, hy, rfl⟩ | ⟨x, hxx, rfl⟩) | ⟨z, hzz, rfl⟩)
    · exact h.1 y ⟨lt_of_lt_of_le (by linarith) hy.1, hy.2⟩
    · exact h.2 x hxx
    · exact (hs _ hzz).1
  have hl : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine ⟨start L, e, point L '' S, point L (focus L v), hx, he, ?_, he'', ?_, ?_, ?_, ?_,
    ⟨_, Or.inr ⟨_, right_mem_segment ℝ 0 v, rfl⟩, rfl⟩, hc.1, hc.2⟩
  · rw [change, factor_real, ← ofReal_div, ofReal_re]
    exact div_pos hx (shell_pos hb hx.le)
  · refine ⟨vertical 2 (3*e), Or.inl (Or.inl ⟨_, ⟨le_rfl, he'⟩, rfl⟩), ?_⟩
    unfold point start vertical
    push_cast
    ring
  · have hs' : IsCompact (segment ℝ (0:ℂ) v) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact (((isCompact_Icc.image hv).union (isCompact_Icc.image hh)).union
      (hs'.image hf)).image hp
  · apply IsPreconnected.image _ _ hp.continuousOn
    refine IsPreconnected.union center (Or.inr ⟨_, ⟨le_rfl, hl⟩, rfl⟩)
      ⟨0, left_mem_segment ℝ _ _, by simp [focus]⟩ ?_
      ((convex_segment (0:ℂ) v).isPreconnected.image _ hf.continuousOn)
    exact IsPreconnected.union (horizontal 2) ⟨_, ⟨he', le_rfl⟩, rfl⟩
      ⟨2, ⟨hl, le_rfl⟩, rfl⟩ (isPreconnected_Icc.image _ hv.continuousOn)
      (isPreconnected_Icc.image _ hh.continuousOn)
  · rintro _ ⟨w, hw, rfl⟩
    have hi := hu w hw
    have hn := tilt_ne (.inl hi)
    have hh' : (L:ℂ) + w ≠ 0 := fun h => hn (by simp [tilt,h])
    obtain ⟨hn', h₁⟩ := activity_of_ne hL hh' hn
    refine ⟨hn', ?_⟩
    rw [h₁, inverse_scale]
    simp only [div_im, ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]
    exact neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pos_scale hL) hi) (normSq_pos.mpr hn))

end
end MayerRatios.Focal
