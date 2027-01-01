module

public import ReceiverTest.NoCollision
public import ReceiverTest.EmptyEvent
public import ReceiverTest.RareEvents

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open Fitting Matching

/-- The standard normal limit with known mean is equivalent to a diverging total. See `ext:normal`. -/
theorem knownCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (fun t => (P n).real {ω | knownZ (degree x n) ω.1 ≤ t})
      normalCDF) atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => n * degree x n) atTop atTop := by
  obtain ⟨R,hR,hr⟩ := poissonCoupling x b hc
  have hm (n : ℕ) : IsProbabilityMeasure (aggregate R n) := map_probability (R n) _
  have hg : graphNull x b (aggregate R) := fun n => ⟨(hr.1 n).1,(hr.1 n).2.1⟩
  have he := same_graph hl hg
  simp_rw [fun n => law_known (he n)]
  constructor
  · intro hz
    apply total_required hc hr.1 (rareExact x b R hc hr)
    exact atom_small (fun n => knownZ (degree x n))
      (fun n => (0 - n * phi (degree x n))/knownScale x n)
      (by intro n A ha; rw [knownZ, emptyGain A ha]; rfl) hz
  · intro ht
    exact known_limit hc hr.1
      (scoreBounds x b (aggregate R) hc hg) (sparseEstimate x b R hc hr)
      (fun k hk hd => rareExpanded x b R hc hr k hk hd (ht.comp hk)) ht

namespace Fitting

lemma plugin_sufficient (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P)
    (hu : Tendsto (fun n : ℕ => n * degree x n ^ 2) atTop atTop) :
    Tendsto (fun n => kolmogorov (fun t => (P n).real {ω | pluginZ ω.1 ≤ t}) normalCDF)
      atTop (𝓝 0) := by
  obtain ⟨R,hR,hr⟩ := poissonCoupling x b hc
  have hm (n : ℕ) : IsProbabilityMeasure (aggregate R n) := map_probability (R n) _
  have hg : graphNull x b (aggregate R) := fun n => ⟨(hr.1 n).1,(hr.1 n).2.1⟩
  have he := same_graph hl hg
  simp_rw [fun n => law_plugin (he n)]
  have ht := mean_grows hc hu
  exact plugin_limit hc hr
    (scoreBounds x b (aggregate R) hc hg) (sparseEstimate x b R hc hr)
    (fun k hk hd => rareExpanded x b R hc hr k hk hd (ht.comp hk)) hu

lemma plugin_total (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P)
    (hz : Tendsto (fun n => kolmogorov
      (fun t => (P n).real {ω | pluginZ ω.1 ≤ t}) normalCDF) atTop (𝓝 0)) :
    Tendsto (fun n => n * degree x n) atTop atTop := by
  obtain ⟨R,hR,hr⟩ := poissonCoupling x b hc
  have hm (n : ℕ) : IsProbabilityMeasure (aggregate R n) := map_probability (R n) _
  have hg : graphNull x b (aggregate R) := fun n => ⟨(hr.1 n).1,(hr.1 n).2.1⟩
  have he := same_graph hl hg
  simp_rw [fun n => law_plugin (he n)] at hz
  apply total_required hc hr.1 (rareExact x b R hc hr)
  exact atom_small (fun _ => pluginZ) (fun _ => 0) (by intro n A ha; simp [pluginZ,ha]) hz

end Fitting

end ReceiverTest
