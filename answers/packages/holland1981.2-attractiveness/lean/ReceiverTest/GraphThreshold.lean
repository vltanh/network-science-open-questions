module

public import ReceiverTest.ScoreTransfer
public import ReceiverTest.Threshold
public import ReceiverTest.Critical

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open Matching

/-- Under the dense score estimates the true null law has chi-square calibration precisely above square root mean degree. See `thm:main`. -/
theorem graphThreshold (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (hq : scoreEstimates x b P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by
  obtain ⟨Q,hi,hl',he,hq',hs⟩ := recouple hc hl hq
  simp_rw [fun n => same_cdf (he n), fun n => same_mean (he n)]
  exact receiverThreshold x b Q hc hl' hq' hs

/-- The dense score estimates give the displaced normal comparison and the nonzero critical error. See `ext:critical`. -/
theorem graphCritical (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (hq : scoreEstimates x b P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by
  obtain ⟨Q,hi,hl',he,hq',hs⟩ := recouple hc hl hq
  simp_rw [fun n => same_mean (he n)] at hlim
  simp_rw [fun n => same_cdf (he n)]
  exact criticalLaw x b Q hc hl' hq' hs a ha hlim

end ReceiverTest
