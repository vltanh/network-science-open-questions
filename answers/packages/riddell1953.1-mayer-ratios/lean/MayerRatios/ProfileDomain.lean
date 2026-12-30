module

public import MayerRatios.ProfileInsertion

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Profile Shore

/-- A common zero-free region for all finite activity profiles. -/
theorem fieldDomain {d : ℕ} (hd : 0 < d) {f v : Space d → ℝ} (hf : Repulsive f)
    (hv : Gate v) (hi : Integrable v) {z : ℂ}
    (hz : ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)) :
    (∑' n, (((∫ X : Fin n → Space d, (∏ i, v (X i)) * boltzmann f X) /
      n.factorial : ℝ) : ℂ) * z^n) ≠ 0 := by
  exact fun he => impossible hf ⟨hv.meas,hv.nonneg,hi⟩ (survival hd hf hv hi hz he)

theorem regionDomain {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : Set (Space d)} (ha : MeasurableSet A) (hv : volume A ≠ ⊤) {z : ℂ}
    (hz : ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)) : gasSum f A z ≠ 0 :=
  fieldDomain hd hf (v:=mask A)
    ⟨measMask ha,fun x => (maskLimits A x).1,fun x => (maskLimits A x).2⟩
    (maskField ha hv).int hz

/-- No point of the convergence circle other than the negative edge attracts zeros. -/
theorem onlyEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {A : ℕ → Set (Space d)} (ha : ∀ n, MeasurableSet (A n)) (hv : ∀ n, volume (A n) ≠ ⊤)
    {z : ℕ → ℂ} {w : ℂ} (hw : ‖w‖ = radius f) (ht : Tendsto z atTop (𝓝 w))
    (hz : ∀ n, gasSum f (A n) (z n) = 0) : w = -(radius f:ℂ) := by
  have hr := (activityLaw hd hf).1
  have hu : w ≠ 0 := norm_pos_iff.mp (hw.trans_gt hr)
  have h : radius f * (1 + (1+w.re/‖w‖)/2^35) ≤ ‖w‖ := by
    have hl := (tendsto_const_nhds (x:=radius f)).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).add
        (((tendsto_const_nhds (x:=(1:ℝ))).add ((Complex.continuous_re.tendsto w |>.comp ht).div
          ht.norm (norm_ne_zero_iff.mpr hu))).div_const ((2:ℝ)^35)))
    exact le_of_tendsto_of_tendsto' hl ht.norm fun n =>
      le_of_not_gt fun hlt => regionDomain hd hf (ha n) (hv n) hlt (hz n)
  rw [hw] at h
  have h₁ : w.re ≤ -radius f := by
    have h' := (mul_le_iff_le_one_right hr).mp h
    have h'' : w.re / radius f ≤ -1 := by linarith
    linarith [(div_le_iff₀ hr).mp h'']
  have h₂ := Complex.re_le_norm (-w)
  rw [Complex.neg_re,norm_neg,hw] at h₂
  have h₃ : w.re = -radius f := by linarith
  have h₄ := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply,h₃,hw] at h₄
  have h₅ : w.im = 0 := by nlinarith
  exact Complex.ext (by simp [h₃]) (by simp [h₅])

end
end MayerRatios
