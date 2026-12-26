module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory

namespace CriticalSlope

variable {I A : Type*} [DecidableEq I]

/-- Replace the coordinates in a set by a second sample. -/
def mix (s : Finset I) (x y : I → A) : I → A := fun i => if i ∈ s then y i else x i

def Agrees (s : Finset I) (x y : I → A) : Prop := ∀ i ∈ s, y i = x i

def Drops (E : Set (I → A)) (i : I) : Set ((I → A) × (I → A)) :=
  {p | p.1 ∈ E ∧ mix {i} p.1 p.2 ∉ E}

variable [MeasurableSpace A]

/-- The observed sets after each step of a deterministic decision algorithm.
An idle step leaves the observed set unchanged. -/
structure Plan (E : Set (I → A)) (T : ℕ) where
  seen : ℕ → (I → A) → Finset I
  event : MeasurableSet E
  fibers : ∀ t ≤ T, ∀ s, MeasurableSet {x | seen t x = s}
  empty : ∀ x, seen 0 x = ∅
  one : ∀ t < T, ∀ x, seen (t+1) x = seen t x ∨
    ∃ i ∉ seen t x, seen (t+1) x = insert i (seen t x)
  causal : ∀ t ≤ T, ∀ x y, Agrees (seen t x) x y → seen t y = seen t x
  next : ∀ t < T, ∀ x y, Agrees (seen t x) x y → seen (t+1) y = seen (t+1) x
  decides : ∀ x y, Agrees (seen T x) x y → (y ∈ E ↔ x ∈ E)

variable {E : Set (I → A)} {T : ℕ}

def Plan.queried (P : Plan E T) (i : I) : Set (I → A) := {x | i ∈ P.seen T x}

end CriticalSlope
