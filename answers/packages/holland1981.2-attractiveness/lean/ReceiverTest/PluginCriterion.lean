module

public import ReceiverTest.KnownCriterion
public import ReceiverTest.RareCollision
public import ReceiverTest.RareScale

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open Fitting

/-- Estimating the mean moves the threshold to collisions. See `ext:normal`. -/
theorem pluginCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (fun t => (P n).real {ω | pluginZ ω.1 ≤ t}) normalCDF)
      atTop (𝓝 0) ↔ Tendsto (fun n : ℕ => n * degree x n ^ 2) atTop atTop := by
  constructor
  · intro hz
    have ht := plugin_total x b P hc hl hz
    by_contra h
    obtain ⟨a,ha,k,hk,hu⟩ := finite_subseq
      (d := fun n => n * degree x n ^ 2) (Eventually.of_forall fun n => by positivity) h
    exact exclude_collision (P := P) ha hk
      (collisionAlong x b P hc hl k hk a ha (ht.comp hk) hu)
      (rareScale x b P hc hl k hk a ha (ht.comp hk) hu) hz
  · exact plugin_sufficient x b P hc hl

end ReceiverTest
