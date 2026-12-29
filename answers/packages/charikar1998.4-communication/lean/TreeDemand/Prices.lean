module

public import TreeDemand.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeDemand

variable {V : Type}

/-- A three-label price bounds the cost for one orientation. See `lem:local`. -/
theorem localPrice (u x y v : Label) :
    34 ≤ price terminal pairCost u x y v + 2 * reward u v := by
  exact (by decide : ∀ i j k l : Label, 34 ≤ price terminal pairCost i j k l + 2 * reward i l)
    u x y v

/-- Explicit auxiliary labels attain the local bound for binary end labels. See `lem:attain`. -/
theorem attain (u v : Label) :
    price terminal pairCost (bit u) (leftAux u v) (rightAux u v) (bit v) + 2 * reward u v = 34 ∧
    reward u v + reward v u = crossing u v := by
  revert u v
  decide

end TreeDemand
