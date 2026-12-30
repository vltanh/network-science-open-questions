module

public import MayerRatios.Background
public import MayerRatios.RootSymmetry

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}

/-- Contribution when a prescribed pair is differentiated. -/
def pivot [Fintype ι] (f h : Space d → ℝ) (e : Sym2 (Option ι)) (x : ι → Space d) :=
  (-1:ℝ)^Fintype.card ι * ∑ G ∈ connectedGraphs ι,
    if e ∈ G.edgeFinset then bondFactor h x e * ∏ a ∈ G.edgeFinset.erase e, bondFactor f x a else 0

/-- The pin and the distinguished second site in a split list of labels. -/
def edge (ι : Type) : Sym2 (Option (Option ι)) := Sym2.mk none (some none)

end
end MayerRatios.Variation
