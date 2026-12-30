module

public import MayerRatios.ThresholdArcAxis

@[expose] public section

namespace MayerRatios.Threshold.Curve

open Filter Topology MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

variable {u : ℝ → ℝ}

theorem start_limit (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    (hu : ∀ y ∈ Set.Ioo 0 (Real.pi / a), angle a τ (u y) y = 0)
    (h₀ : 0 < u 0) (hb : balance τ (u 0) = 0) :
    Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)) := by
  have hp := div_pos Real.pi_pos ht.pos
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨x, hx, hx'⟩ := exists_between (max_lt (show 0 < u 0 from h₀) h)
    have hxp := (le_max_left _ _).trans_lt hx
    have hmx := (le_max_right _ _).trans_lt hx
    have hl : balance τ x < 0 := by
      rw [← hb]
      exact balance_increasing ht hxp.le h₀.le hx'
    have hn := div_neg_of_neg_of_pos hl (mul_pos hxp (axis ht x).1)
    filter_upwards [Ioo_mem_nhdsGT hp, (axis_slope ht hd hxp).eventually (gt_mem_nhds hn)]
      with y hy hy'
    have hy₀ := neg_of_mul_neg_right hy' (inv_pos.mpr hy.1).le
    refine hmx.trans ((angle_mono ht hd hy).lt_iff_lt.mp ?_)
    exact hy₀.trans_eq (hu y hy).symm
  · intro x hx
    have hxp := h₀.trans hx
    have hl : 0 < balance τ x := by
      rw [← hb]
      exact balance_increasing ht h₀.le hxp.le hx
    have hn := div_pos hl (mul_pos hxp (axis ht x).1)
    filter_upwards [Ioo_mem_nhdsGT hp, (axis_slope ht hd hxp).eventually (lt_mem_nhds hn)]
      with y hy hy'
    have hy₀ := pos_of_mul_pos_right hy' (inv_pos.mpr hy.1).le
    exact (angle_mono ht hd hy).lt_iff_lt.mp ((hu y hy).trans_lt hy₀)

theorem end_limit (ht : Thresholds a τ)
    (hu : ∀ y ∈ Set.Ioo 0 (Real.pi / a), angle a τ (u y) y = 0)
    (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s) :
    Tendsto u (𝓝[<] (Real.pi / a)) atBot := by
  have hp := div_pos Real.pi_pos ht.pos
  apply tendsto_atBot.mpr
  intro b
  have hs : 0 < (pt b (Real.pi / a)).im := by simpa
  have hc : ContinuousAt (fun y => (pt b y).arg) (Real.pi / a) :=
    (continuousAt_arg (on_slit hs)).comp (f := pt b) (by unfold pt; fun_prop)
  have hm : ContinuousAt (fun y => a*y) (Real.pi / a) := by fun_prop
  have hb : (pt b (Real.pi / a)).arg < a*(Real.pi / a) := by
    rw [mul_div_cancel₀ _ ht.pos.ne']
    exact arg_lt_pi_iff.mpr (Or.inr hs.ne')
  have hh := hc.tendsto.eventually_lt hm.tendsto hb
  filter_upwards [Ioo_mem_nhdsLT hp, hh.filter_mono nhdsWithin_le_nhds] with y hy hy'
  have hlo := (logF_bounds ht (s := pt b y) (by simpa using Set.Ioo_subset_Ico_self hy)).1
  rw [pt_im] at hlo
  have hz : 0 < angle a τ b y := by
    rw [angle_eq]
    exact sub_pos.mpr (hy'.trans_le hlo)
  exact ((angle_mono ht hd hy).lt_iff_lt.mp ((hu y hy).trans_lt hz)).le

theorem horizontal_bound {c : ℝ} (h : ContinuousOn u (Set.Ico 0 c))
    (he : Tendsto u (𝓝[<] c) atBot) :
    ∃ M : ℝ, ∀ y ∈ Set.Ico 0 c, u y < M := by
  obtain ⟨b, hb, h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (he.eventually (eventually_lt_atBot 0))
  have hc := h.mono (show Set.Icc 0 b ⊆ Set.Ico 0 c from fun _ hx =>
    ⟨hx.1, hx.2.trans_lt hb⟩)
  obtain ⟨d, hd⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 (d+1), fun y hy => ?_⟩
  rcases le_or_gt y b with hby | hby
  · exact lt_max_of_lt_right (lt_add_of_le_of_pos
      (hd (Set.mem_image_of_mem _ (show y ∈ Set.Icc 0 b from ⟨hy.1, hby⟩))) zero_lt_one)
  · exact lt_max_of_lt_left (h₁ (show y ∈ Set.Ioo b c from ⟨hby, hy.2⟩))

theorem arc_u (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s) :
    ∃ u : ℝ → ℝ, 0 < u 0 ∧
      (∀ y ∈ Set.Ico 0 (Real.pi / a), angle a τ (u y) y = 0) ∧
      ContinuousOn u (Set.Ico 0 (Real.pi / a)) ∧ Tendsto u (𝓝[<] (Real.pi / a)) atBot := by
  obtain ⟨x, hx, hb⟩ := balance_root ht hd
  let v (y : ℝ) := if hy : y ∈ Set.Ioo 0 (Real.pi / a) then (zero_angle ht hd hy).choose else x
  have hv : ∀ y ∈ Set.Ioo 0 (Real.pi / a), angle a τ (v y) y = 0 := by
    intro y hy
    rw [show v y = _ from dite_eq_left hy]
    exact (zero_angle ht hd hy).choose_spec.1
  have hv₀ : v 0 = x := by simp [v]
  have hp : 0 < v 0 := hv₀.symm ▸ hx
  have hs := start_limit ht hd hv hp (hv₀.symm ▸ hb)
  refine ⟨v, hp, ?_, ?_, end_limit ht hv hd⟩
  · intro y hy
    rcases hy.1.eq_or_lt with h | h
    · subst y
      exact axis_angle ht hp
    exact hv y ⟨h, hy.2⟩
  · intro y hy
    rcases hy.1.eq_or_lt with h | h
    · subst y
      exact (continuousWithinAt_Ioi_iff_Ici.mp hs).mono Set.Ico_subset_Ici_self
    exact (interior_arc ht hd hv ⟨h, hy.2⟩).1.continuousAt.continuousWithinAt

end
end MayerRatios.Threshold.Curve
