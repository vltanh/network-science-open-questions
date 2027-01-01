module

public import CliqueSubdivisions.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Bare

def coreCost {n : ℕ} (S : EdgeSet n) :=
  ∑ v ∈ core (host S), let d := (nbr (host S) (core (host S)) v).card; (d-2)*(d+1)

def ready {n : ℕ} (B k : ℕ) (S : EdgeSet n) :=
  k^7 ≤ coreSurplus S ∧ 32 ≤ coreSize S ∧ 160*coreCost S ≤ coreSize S ∧
    hubs 3 B S ∧ ¬ hubs (B+1) 1 S

end Bare
end CliqueSubdivisions
