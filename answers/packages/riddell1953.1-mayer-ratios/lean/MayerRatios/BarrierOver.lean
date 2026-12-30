module

public import MayerRatios.BarrierOverScale

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory Metric Over
open scoped Classical
noncomputable section

/-- Continuation of the real positive root can fall strictly behind a competing root. -/
theorem competitor {h ε : ℝ} (hh : 0 < h) (hw : h ≤ 1) (he : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ),
      ∃ a r : ℝ, 0 < r ∧ r < a ∧ r < ε * (a-r) ∧ ∃ P : ℂ → ℂ,
        AnalyticOnNhd ℂ P (Metric.ball (a:ℂ) r) ∧
        (∀ x : ℝ, (x:ℂ) ∈ Metric.ball (a:ℂ) r →
          (P x).im = 0 ∧ 0 < (P x).re ∧ H h p x (P x) = 0) ∧
        ∃ z ∈ Metric.ball (a:ℂ) r, ∃ s : ℂ, H h p z s = 0 ∧ (P z).re < s.re := by
  obtain ⟨r,hr,hr₀,hrε,W,hL,hB⟩ := common_disk hh he
  have hs := Over.scaled hh hr hL (fun z hz => (hB (t := 0) (by simpa using hr) hz).1)
  have ht := level_tendsto hh
  have hu : ∀ᶠ X : ℝ in atTop, ‖(X:ℂ)⁻¹‖ < r := by
    have hl : Tendsto (fun X : ℝ => (X:ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_zero, Complex.ofReal_inv] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
    exact hl.norm.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    ht.eventually (eventually_gt_atTop h⁻¹),ht.eventually hu,ht.eventually hs]
    with p hp hp' hx hx' hwin
  let X := level h p
  have hX : 1 < X := ((one_le_inv₀ hh).mpr hw).trans_lt hx
  let M := X * Real.exp X / p
  have hp₀ : 0 < p := hp
  have hM : 0 < M := by positivity
  have hb := balance hh hp₀ hp'
  have hm := scale_eq (X := X) hp₀
  have hbranch : ∀ z ∈ ball (1/2 : ℂ) r, Branch h W ((X:ℂ)⁻¹,z) := fun _ hz => hB hx' hz
  obtain ⟨w,hw₀,hd,hξ,hneg⟩ := hwin
  refine ⟨M*(1/2),M*r,mul_pos hM hr,mul_lt_mul_of_pos_left hr₀ hM,?_,lift X M W,
    lift_analytic hM hbranch,lift_real hX hM hb hm hbranch,
    lift_competitor hX hM hb hm hw₀ hd hξ hneg⟩
  exact (mul_lt_mul_of_pos_left hrε hM).trans_eq (by ring)

end
end MayerRatios.Barrier
