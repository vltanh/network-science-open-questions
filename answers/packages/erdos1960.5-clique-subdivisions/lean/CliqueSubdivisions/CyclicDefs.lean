module

public import CliqueSubdivisions.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

/-- Vertices whose component meets the full core. -/
def cyc (S : EdgeSet n) :=
  univ.filter fun v => ∃ u ∈ core (host S), (host S).Reachable v u

/-- Component of v after removing all edges internal to the full core. -/
def cluster (S : EdgeSet n) (v : Fin n) :=
  univ.filter fun x =>
    (host (S.filter fun e => ¬ (edgeLabels n e).val ⊆ core (host S))).Reachable v x

end

end CliqueSubdivisions
