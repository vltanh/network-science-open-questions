module

public import Isolation.Peeling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Isolation

variable {V : Type} [Fintype V]

/-- Greedy deletion leaves a linear pool of eligible labels. See `lem:separated`. -/
theorem separated (n k x : ℝ) (hn : 0 < n) (hk : 16384*k ≤ n)
    (hx : n/100 ≤ x) :
    n/256 ≤ x - 68*k := by
  linarith

/-- An injection bound precludes an admissible width. See `lem:obstruction`. -/
theorem obstruction (C D : ℝ) (hc : 0 < C) (hd : C ≤ D) :
    1/2 ≤ D/(C+D) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

end Isolation
