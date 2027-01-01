module

public import CliqueSubdivisions.CyclicDefs
public import CliqueSubdivisions.Core
public import CliqueSubdivisions.Process

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {n : ℕ}

/-- The vertices whose degree in the full core reaches D. -/
def qualified (G : SimpleGraph (Fin n)) (D : ℕ) :=
  (core G).filter fun v => D ≤ (nbr G (core G) v).card

/-- The old edge in the label set with one more vertex. -/
def oldLabel (e : Fin (n.choose 2)) : Fin ((n+1).choose 2) :=
  (edgeLabels (n+1)).symm
    ⟨(edgeLabels n e).val.image Fin.castSucc,mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_image_of_injective _ (Fin.castSucc_injective _)]
      exact (mem_powersetCard.mp (edgeLabels n e).property).2⟩⟩

/-- The edge from the inserted vertex to i. -/
def starLabel (i : Fin n) : Fin ((n+1).choose 2) :=
  (edgeLabels (n+1)).symm
    ⟨{Fin.last n,i.castSucc},mem_powersetCard.mpr
      ⟨subset_univ _,card_pair (Fin.castSucc_ne_last i).symm⟩⟩

/-- Insert a vertex with the prescribed set of neighbours. -/
def attachVertex (S : EdgeSet n) (A : Finset (Fin n)) : EdgeSet (n+1) :=
  S.image oldLabel ∪ A.image starLabel

/-- A contact in this set has a root of core degree at least three. -/
def badContact (S : EdgeSet n) :=
  univ.filter fun v => ∃ r ∈ qualified (host S) 3, r ∈ cluster S v

end

end CliqueSubdivisions
