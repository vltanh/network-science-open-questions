module

public import LateClique.DisconnectionDefs
public import LateClique.TailDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN COMPONENT MOMENT DEFINITIONS
namespace LateClique

variable {s k n K : ℕ}

def adjacency (E : EdgeSet k) : Graph (Fin k) :=
  fun x y => (x,y) ∈ E ∨ (y,x) ∈ E

def isomorphic {k' : ℕ} (E : EdgeSet k) (F : EdgeSet k') : Prop :=
  ∃ e : Fin k ≃ Fin k', ∀ x y, adjacency E x y ↔ adjacency F (e x) (e y)

abbrev AutoGroup (E : EdgeSet k) :=
  {e : Equiv.Perm (Fin k) // ∀ x y, adjacency E (e x) (e y) ↔ adjacency E x y}

abbrev Labeling (E : EdgeSet k) (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  {e : Fin k ≃ ↥S // ∀ x y, G (e x).val (e y).val ↔ adjacency E x y}

abbrev Copies (E : EdgeSet k) (G : Graph (Fin n)) :=
  {S : Finset (Fin n) // separated G S ∧ Nonempty (Labeling E G S)}

abbrev Parts (r : Fin s → ℕ) := Σ i, Fin (r i)
abbrev Pieces (m r : Fin s → ℕ) := Σ u : Parts r, Fin (m u.1)

variable {m r : Fin s → ℕ}

def assembles (e : Pieces m r ≃ Fin K) (E : ∀ i, EdgeSet (m i)) (F : EdgeSet K) : Prop :=
  (∀ u : Parts r, ∀ x y,
    adjacency F (e ⟨u,x⟩) (e ⟨u,y⟩) ↔ adjacency (E u.1) x y) ∧
  ∀ u v : Parts r, u ≠ v → ∀ x y, ¬adjacency F (e ⟨u,x⟩) (e ⟨v,y⟩)

def orderedCopies (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) (G : Graph (Fin n)) :=
  ∏ i, (Fintype.card (Copies (E i) G)).descFactorial (r i)

def automorphismFactor (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) :=
  ∏ i, (Fintype.card (AutoGroup (E i)))^(r i)

def mixedMoment (n d : ℕ) (r : Fin s → ℕ) (E : ∀ i, EdgeSet (m i)) : ℝ :=
  run d (fun G : Graph (Fin n) => indicator (regular d) G * orderedCopies r E G)
    (d*n / 2) emptyGraph / finish n d

end LateClique
-- END COMPONENT MOMENT DEFINITIONS
