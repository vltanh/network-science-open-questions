module

public import LateClique.TailDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN STATE DEFINITIONS
namespace LateClique

variable {k m : ℕ}

/-- A partial target on the first side and an independent active set on the other. -/
structure LastState (d : ℕ) (E U : EdgeSet k) (R : Finset (Fin m))
    (G : Graph (Fin k ⊕ Fin m)) : Prop where
  valid : Valid d univ G
  inside : ∀ x y : Fin k, x < y → (G (Sum.inl x) (Sum.inl y) ↔ (x,y) ∈ E \ U)
  separated : ∀ x y, ¬ G (Sum.inl x) (Sum.inr y)
  deficit : ∀ y, deg G (Sum.inr y) + (if y ∈ R then 1 else 0) = d
  independent : ∀ x ∈ R, ∀ y ∈ R, ¬ G (Sum.inr x) (Sum.inr y)

/-- Terminal regularity with the exact prescribed graph isolated on the first side. -/
def realizes (d : ℕ) (E : EdgeSet k) (G : Graph (Fin k ⊕ Fin m)) : Prop :=
  regular d G ∧ (∀ x y, ¬ G (Sum.inl x) (Sum.inr y)) ∧
    (∀ x y : Fin k, x < y → (G (Sum.inl x) (Sum.inl y) ↔ (x,y) ∈ E))

end LateClique
-- END STATE DEFINITIONS
