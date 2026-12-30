module

public import MayerRatios.Cavity
public import MayerRatios.Bfs
public import MayerRatios.GraftTree

@[expose] public section

namespace MayerRatios.Test

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}

/-- Gate on an undirected root edge. -/
def rootFactor (g : Space d → ℝ) (x : ι → Space d) (e : Sym2 (Option ι)) :=
  match e.out with
  | (none,some j) | (some j,none) => g (x j)
  | _ => 1

def edgeWeight (f g : Space d → ℝ) (x : ι → Space d) (e : Sym2 (Option ι)) :=
  bondFactor f x e * rootFactor g x e

def kernel [Fintype ι] (f g : Space d → ℝ) (x : ι → Space d) :=
  (-1:ℝ)^Fintype.card ι * ∑ G ∈ connectedGraphs ι, ∏ e ∈ G.edgeFinset, edgeWeight f g x e

def hit [Fintype ι] (f g : Space d → ℝ) (y : Option ι → Space d) :=
  1 - ∏ j, (1 - f (y j)*g (y j))

def block [Fintype ι] (f g : Space d → ℝ) (y : Option ι → Space d) :=
  ((-1:ℝ)^Fintype.card ι * connectedKernel ι f (fun j => y (some j) - y none)) * hit f g y

def first (s : Finset ι) (x : Option ι → Space d) :
    Option (Graft.Branch s) → Space d := fun j => x (j.map Subtype.val)

def rest (s : Finset ι) (x : Option ι → Space d) :
    Graft.Trunk s → Space d := fun j => x (some j.val)

end
end MayerRatios.Test
