module

public import SparseColours.FixedConditional
public import SparseColours.FixedPower

@[expose] public section
namespace SparseColours.Fixed

/-- Cores of minimum excess under a fixed positive number of required errors. -/
theorem core_law : CoreLaw where
  proper := proper fixed_budget
  three := three fixed_budget
  classify := classify (proper fixed_budget) (three fixed_budget)
  conditional := conditional (proper fixed_budget) (three fixed_budget)

end SparseColours.Fixed
