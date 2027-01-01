module

public import CliqueSubdivisions.AttachVertex
public import CliqueSubdivisions.InsertionBase

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {Ω : Type} [Fintype Ω] {n m : ℕ}

/-- Independent tags for the unordered pairs of vertices. -/
abbrev Tags (Ω : Type) (n : ℕ) := Fin (n.choose 2) → Ω

def tagWeight (w : Ω → ℝ) (x : Tags Ω n) := ∏ e, w (x e)

def seen (cut : Fin (m+1) → Ω → Prop) (x : Tags Ω n) (i : Fin (m+1)) : EdgeSet n :=
  univ.filter fun e => cut i (x e)

def counts (D : Fin (m+1) → ℕ) (S : Fin (m+1) → EdgeSet n) (i : Fin (m+1)) :=
  supply (host (S i)) (D i)

def restrictTags (x : Tags Ω (n+1)) : Tags Ω n := fun e => x (oldLabel e)

variable (w : Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)

end Arrival
end CliqueSubdivisions
