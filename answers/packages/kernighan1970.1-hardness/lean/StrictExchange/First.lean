module

public import StrictExchange.Cubic

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

-- BEGIN CLAUSE DEFINITIONS
variable {U I : Type} {w : ℕ}

/-- An ordered clause specifies the variable and satisfying value at each position. -/
abbrev Formula (U I : Type) (w : ℕ) := I → Fin w → U × Bool

def TrueAt (φ : Formula U I w) (x : U → Bool) (i : I) (j : Fin w) : Prop :=
  x (φ i j).1 = (φ i j).2

def First (φ : Formula U I w) (x : U → Bool) (i : I) (j : Fin w) : Prop :=
  TrueAt φ x i j ∧ ∀ t, t < j → ¬TrueAt φ x i t

/-- Two positions can occur together as first true literals. -/
def agreement (φ : Formula U I w) : SimpleGraph (I × Fin w) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ x, First φ x a.1 a.2 ∧ First φ x b.1 b.2
  symm := ⟨by rintro a b ⟨e,x,s,t⟩; exact ⟨e.symm,x,t,s⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def positions [Fintype I] (φ : Formula U I w) (x : U → Bool) : Finset (I × Fin w) :=
  univ.filter fun a => First φ x a.1 a.2
-- END CLAUSE DEFINITIONS

variable [Fintype I]

/-- First true positions encode each satisfying assignment exactly once.
    See `thm:first`. -/
theorem first_bijection (φ : Formula U I w) (many : 2 ≤ Fintype.card I)
    (seen : ∀ v, ∃ i, ∀ j, (φ i j).1 = v) :
    Set.BijOn (positions φ) {x | ∀ i, ∃ j, TrueAt φ x i j}
      {s | Witness (agreement φ) (Fintype.card I) s} := by sorry

end StrictExchange
end
