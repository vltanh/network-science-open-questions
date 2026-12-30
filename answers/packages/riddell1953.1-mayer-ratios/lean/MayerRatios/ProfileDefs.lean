module

public import MayerRatios.FrontDefs
public import MayerRatios.TreeBase

@[expose] public section

namespace MayerRatios.Profile

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ}

/-- Site weight evaluated at a particle's position relative to the root. -/
def checkSites (t : Tree ι) (g : Space d → ℝ) (z : ι → Tree.Draw d) (i : ι) :=
  g (t.point z (some i))

def weight [Fintype ι] (t : Tree ι) (f g : Space d → ℝ) (z : ι → Tree.Draw d) :=
  t.weight f z * ∏ i, checkSites t g z i

def amount [Fintype ι] (t : Tree ι) (f g : Space d → ℝ) :=
  ∫ z, weight t f g z ∂Tree.sample ι f

def coefficient (f g : Space d → ℝ) (n : ℕ) :=
  (∑ t : Tree (Fin n), amount t f g) / n.factorial

end
end MayerRatios.Profile
