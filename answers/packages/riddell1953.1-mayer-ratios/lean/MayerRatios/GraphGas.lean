module

public import MayerRatios.Gas
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

namespace MayerRatios

open MeasureTheory Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED GRAPH DEFINITIONS
variable {d : ℕ} {ι : Type}

/-- The root has position zero. -/
def pinned (x : ι → Space d) (v : Option ι) : Space d := v.elim 0 x

/-- The signed pair factor. Evenness makes the choice of endpoints immaterial. -/
def bondFactor (f : Space d → ℝ) (x : ι → Space d) (e : Sym2 (Option ι)) : ℝ :=
  -f (pinned x e.out.1 - pinned x e.out.2)

/-- Connected labelled simple graphs with the root labelled by none. -/
def connectedGraphs (ι : Type) [Fintype ι] : Finset (SimpleGraph (Option ι)) :=
  univ.filter (fun G => G.Connected)

/-- A product over undirected edges, each appearing once. -/
def graphKernel [Fintype ι] (f : Space d → ℝ) (G : SimpleGraph (Option ι))
    (x : ι → Space d) : ℝ := ∏ e ∈ G.edgeFinset, bondFactor f x e

/-- The connected graph sum on a pinned configuration. -/
def connectedKernel (ι : Type) [Fintype ι] (f : Space d → ℝ) (x : ι → Space d) : ℝ :=
  ∑ G ∈ connectedGraphs ι, graphKernel f G x

/-- Signed Mayer coefficients, normalized by the factorial of all labels. -/
def graphMayer (f : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (∫ x, connectedKernel (Fin n) f x ∂volume) / (n+1).factorial

/-- Independent uniform priorities of the nonroot labels. -/
def priorities (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0:ℝ) 1)

namespace Tree

/-- Displacements from the assigned parents of a pinned configuration. -/
def increments (t : Tree ι) (x : ι → Space d) (i : ι) : Space d :=
  x i - pinned x (t.parent i)

/-- Each nonroot is joined to its parent. -/
def mandatory [Fintype ι] (t : Tree ι) : Finset (Sym2 (Option ι)) :=
  univ.image fun i => Sym2.mk (some i) (t.parent i)

/-- Orient equal-level pairs by increasing priority and adjacent-level pairs
toward the preceding level. Only a potential parent outranking the actual
parent can give an optional adjacent-level edge. -/
def optional [Fintype ι] (t : Tree ι) (p : ι → ℝ) : Finset (Sym2 (Option ι)) :=
  ((univ : Finset (ι × ι)).filter (fun ij =>
    (t.depth ij.1 = t.depth ij.2 ∧ p ij.1 < p ij.2) ∨
    (t.depth ij.1 = t.depth ij.2 + 1 ∧ (t.parent ij.1).elim 0 p < p ij.2))).image
      fun ij => Sym2.mk (some ij.1) (some ij.2)

def inInterval [Fintype ι] (t : Tree ι) (p : ι → ℝ) (G : SimpleGraph (Option ι)) : Prop :=
  t.mandatory ⊆ G.edgeFinset ∧ G.edgeFinset ⊆ t.mandatory ∪ t.optional p

/-- Tree integrand in absolute positions and priorities. -/
def positioned [Fintype ι] (t : Tree ι) (f : Space d → ℝ)
    (z : (ι → Space d) × (ι → ℝ)) : ℝ :=
  (∏ i, f (t.increments z.1 i)) * t.weight f (fun i => (t.increments z.1 i, z.2 i))

end Tree

-- END SHARED GRAPH DEFINITIONS

end
end MayerRatios
