module

public import DimerLimit.LadderDefs

@[expose] public section

open Finset

namespace DimerLimit.Ladder

noncomputable def balanced (h : ℕ) (e : Finset ℕ) :=
  if e ∈ (range h).image rung then activity (2 : ℕ) h e else (2 : ℕ) * activity (2 : ℕ) h e

noncomputable def reserve (h : ℕ) := 1 / ((24 : ℕ) * ((2 : ℕ) * h + 1 : ℝ))

end DimerLimit.Ladder
