module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ShortDetour

def cost {E : Type} (X : E → ℝ) (P : List E) := (P.map X).sum

def forced {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q : ℝ) (e : E) :=
  ∀ P ∈ paths e, q * X e < cost X P

def short {E : Type} (X : E → ℝ) (b : ℝ) (P : List E) :=
  ∀ i ∈ P, X i ≤ b

def keep {E : Type} (paths : E → Set (List E)) (X : E → ℝ) (q b : ℝ) (e : E) :=
  X e ≤ b ∨ ∀ P ∈ paths e, short X b P → q * X e < cost X P

def works {E : Type} (paths : E → Set (List E)) (W : E → ℝ) (t : ℝ) (H : E → Prop) :=
  ∀ e, H e ∨ ∃ P ∈ paths e, (∀ i ∈ P, H i) ∧ cost W P ≤ t * W e

end ShortDetour
-- END SHARED DEFINITIONS
