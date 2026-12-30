module

public import SparseColours.DifferenceUpper
public import SparseColours.DifferenceLower

@[expose] public section

namespace SparseColours

/-- The binomial translation smooths all unit differences. For the failure
distribution the variance bound makes each fixed-order estimate sharp. -/
theorem sharp_differences (h : BinomialShift) : SharpDifferences where
  statistic := Differences.statistic_bound h
  failure := Differences.failure_bound h
  central := Differences.central_bound

end SparseColours
