module

public import MayerRatios.Activity
public import MayerRatios.Circle
public import MayerRatios.CircleSingular
public import MayerRatios.Connected

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Signs, consecutive ratios and the circle of convergence for the graph integrals. -/
theorem consecutiveCoefficients {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    0 < radius f ∧ (∀ n : ℕ, 0 < (-1:ℝ)^n * graphMayer f (n+1)) ∧
    Tendsto (fun n => graphMayer f (n+2) / graphMayer f (n+1)) atTop (𝓝 (-(radius f)⁻¹)) ∧
    (∀ z : ℂ, ‖z‖ < radius f → Summable (fun n => (graphMayer f n : ℂ) * z^n)) ∧
    (∀ z : ℂ, radius f < ‖z‖ → ¬Summable (fun n => (graphMayer f n : ℂ) * z^n)) := by
  rw [graphMayer_eq_mayer hf]
  obtain ⟨hr,hl,hi,ho⟩ := activityLaw hd hf
  refine ⟨hr,?_,hl,hi,ho⟩
  intro n
  have hm : 0 < mass f := hf.pos
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) ((growthBounds hd hf).2.2.1 n).1
  rw [mayer,← mul_div_assoc,← mul_assoc,← mul_pow,neg_one_mul,neg_neg]
  positivity

/-- The exceptional point is exactly the negative endpoint of the activity disc. -/
theorem uniqueSingularity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (w : ℂ) (hw : ‖w‖ = radius f) :
    (¬∃ P : ℂ → ℂ, AnalyticAt ℂ P w ∧
      ∀ᶠ z in 𝓝[Metric.ball (0:ℂ) (radius f)] w,
        P z = ∑' n, (graphMayer f n : ℂ) * z^n) ↔ w = -(radius f : ℂ) := by
  rw [graphMayer_eq_mayer hf]
  refine ⟨fun h => ?_, fun he => by subst w; exact pressureSingularity hd hf⟩
  by_contra hn
  have hr := (activityLaw hd hf).1
  have hnw : 0 < ‖w‖ := hw.symm ▸ hr
  have hlt : -‖w‖ < w.re := by
    refine lt_of_le_of_ne (neg_le_of_abs_le (Complex.abs_re_le_norm w)) ?_
    intro he
    apply hn
    have hi := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at hi
    apply Complex.ext
    · simp [← hw,he]
    simp only [Complex.neg_im,Complex.ofReal_im,neg_zero]
    nlinarith [congrArg (fun a : ℝ => a^2) he]
  have hpos : 0 < 1 + w.re / ‖w‖ := by
    rw [← neg_lt_iff_pos_add',lt_div_iff₀ hnw]
    simpa using hlt
  have hi : ‖w‖ < radius f * (1 + (1+w.re/‖w‖)/2^35) :=
    hw.trans_lt (lt_mul_of_one_lt_right hr (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨P,hP,hdP⟩ := pressureContinuation hd hf
  let U := {z : ℂ | ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)}
  have hu : U ∈ 𝓝 w := by
    have hnz : ‖w‖ ≠ 0 := hnw.ne'
    have ha : ContinuousAt (fun z : ℂ => radius f * (1 + (1+z.re/‖z‖)/2^35)) w := by
      fun_prop (disch := exact hnz)
    exact (continuousAt_id.norm.tendsto.eventually_lt ha.tendsto hi)
  have hdif : DifferentiableOn ℂ P U := fun z hz => (hdP z hz).differentiableWithinAt
  apply h
  refine ⟨P,hdif.analyticAt hu,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hP z (by simpa using hz)).tsum_eq.symm

end
end MayerRatios
