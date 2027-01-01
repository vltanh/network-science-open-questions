module

public import ReceiverTest.GraphThreshold
public import ReceiverTest.ScoreCLT
public import ReceiverTest.ColumnCentering
public import ReceiverTest.DenseScales
public import ReceiverTest.GoodProbability

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

/-- The uniform likelihood expansion on the graph probability space. See `lem:expansion`. -/
theorem likelihoodExpansion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log n ^ 10 ≤ degree x n →
      (P n).real {ω | δ*Real.sqrt n < |receiverGain ω.1 - quadraticScore (x n) (b n) ω.1 -
        columnRemainder (x n) (b n) ω.1|} < ε := by
  intro δ hδ ε hε
  filter_upwards [Dense.on_good x b hc δ hδ, Dense.goodProbability x b P hc hl ε hε]
    with n h₁ h₂
  intro hn
  refine lt_of_le_of_lt (measureReal_mono ?_) (h₂ hn)
  exact fun ω hω hg => (not_lt.mpr (h₁ hn ω.1 hg)) hω

/-- The score estimates for `cor:large` hold under comparability and dyad independence. -/
theorem scoreBounds (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    scoreEstimates x b P := by
  exact ⟨scoreCharacteristic x b P hc hl, columnCentering x b P hc hl,
    likelihoodExpansion x b P hc hl⟩

/-- The exact range of chi-square calibration for equal attractiveness. See `thm:main`. -/
theorem wilksCriterion (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by
  exact graphThreshold x b P hc hl (scoreBounds x b P hc hl)

/-- The law at the threshold and the limiting Kolmogorov distance. See `ext:critical`. -/
theorem criticalWindow (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by
  exact graphCritical x b P hc hl (scoreBounds x b P hc hl) a ha hlim

end ReceiverTest
