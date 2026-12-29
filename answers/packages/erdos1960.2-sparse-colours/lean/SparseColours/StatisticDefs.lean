module

public import SparseColours.ChromaticDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

variable {V A : Type} [Fintype V]

def edgeBag {m : ℕ} (ω : Fresh V m) : Multiset (Pair V) := ↑(List.ofFn ω.val)

/-- Adding an edge with an isolated first endpoint preserves the statistic. -/
def ignoresLeaves (F : Multiset (Pair V) → A) : Prop :=
  ∀ x (e : Pair V), (∀ a ∈ x, incident e.val.1 a ≠ true) → F (e ::ₘ x) = F x

/-- Distribution of a statistic under uniform sampling without replacement. -/
def statLaw (m : ℕ) (F : Multiset (Pair V) → A) (a : A) : ℝ :=
  avg fun ω : Fresh V m => if F (edgeBag ω) = a then 1 else 0

end SparseColours
