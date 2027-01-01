module

public import ReceiverTest.PluginBounds

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

theorem pluginResidual (x : Odds) (b : ℕ → ℝ) (R : CellRows)
    [∀ n, IsProbabilityMeasure (R n)] (hc : comparable x b) (hr : cellBounds x b R)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (a : ℝ) (ha : 0 ≤ a)
    (hd : Tendsto (fun i => degree x (k i)) atTop (𝓝 a))
    (ht : Tendsto (fun i => k i * degree x (k i)^2) atTop atTop) :
    let s := fun i => Real.sqrt (k i) * Real.sqrt (projectedVariance (degree x (k i)))
    let Q := fun i => aggregate R (k i)
    negligible Q s (fun i ω => k i * (phi (sampleDegree ω.1) - phi (degree x (k i))) -
      deriv phi (degree x (k i)) * ((∑ j, (ω.2 j : ℝ)) - k i * degree x (k i))) ∧
    negligible Q s (fun i ω => Real.sqrt (k i) * Real.sqrt (projectedVariance (sampleDegree ω.1)) -
      s i) := by
  have hag (n : ℕ) : IsProbabilityMeasure (aggregate R n) := Matching.map_probability (R n) _
  have hn := hk.eventually (eventually_gt_atTop 0)
  have hp : ∀ᶠ i in atTop, 0 < degree x (k i) := hn.mono (fun _ hi => degree_pos hc hi)
  have h (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, (aggregate R (k i)).real {ω |
        let d := degree x (k i)
        let s := Plugin.scale (k i) d
        δ*s < |Plugin.correction (k i) d (arcCount ω.1) (∑ j, (ω.2 j:ℝ))| ∨
        δ*s < |Plugin.scale (k i) (sampleDegree ω.1) - s|} < ε := by
    obtain ⟨L,hL,hE⟩ := Plugin.total_tails x b R hc hr (a+1) (by positivity) ε he
    filter_upwards [hn,hd.eventually_lt_const (show a < a+1 by linarith),
      Plugin.uniform_estimates ha hL hδ hn hp hd ht] with i hi hi' hu
    refine (measureReal_mono ?_).trans_lt (hE (k i) hi hi'.le)
    intro ω hω hgood
    obtain ⟨h₁,h₂⟩ := hu (arcCount ω.1,∑ j, (ω.2 j:ℝ)) hgood
    exact Or.elim hω (not_lt.mpr h₁) (not_lt.mpr h₂)
  constructor
  · intro δ hδ ε he
    exact (h δ hδ ε he).mono fun i hi =>
      (measureReal_mono (μ := aggregate R (k i)) (fun _ hω => Or.inl hω)).trans_lt hi
  intro δ hδ ε he
  exact (h δ hδ ε he).mono fun i hi =>
    (measureReal_mono (μ := aggregate R (k i)) (fun _ hω => Or.inr hω)).trans_lt hi

end ReceiverTest
