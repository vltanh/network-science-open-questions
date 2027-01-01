module

public import CliqueSubdivisions.SimplicityAssignment

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Simplicity

/-- The simple graph underlying a shuffled pairing of the word's slots. -/
def wordGraph {s m : ℕ} (v : Word s m) (π : Shuffle m) : SimpleGraph (Fin s) where
  Adj x y := x ≠ y ∧ ∃ i : Slot m, v i = x ∧ v (mate π i) = y
  symm := by
    constructor
    rintro x y ⟨hne,i,hx,hy⟩
    exact ⟨hne.symm,mate π i,hy,by rw [mate_mate,hx]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end

end CliqueSubdivisions.Bare
