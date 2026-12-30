module

public import SparseColours.SlopeUpper

@[expose] public section

namespace SparseColours.Occ

theorem budget_slope : BudgetSlope where
  endpoint_bound _ _ hq := Slope.endpoint_chord hq
  strict_increment _ _ hq := Slope.chord_strict hq
  upper _ _ hq := Slope.upper hq
  optimal _ _ hq := Slope.optimal hq

end SparseColours.Occ
