module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OrderedFlags

open Module

/-- A flag consists of a vector and a functional taking value one on it. -/
abbrev Flag (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  {p : V × Dual F V // p.2 p.1 = 1}

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {t n : ℕ}

/-- One-way incidence of an earlier flag with a later flag. -/
def Arc (p z : Flag F V) : Prop :=
  p.val.2 z.val.1 = 1 ∧ z.val.2 p.val.1 ≠ 1

def Consistent (f : Fin t → Flag F V) : Prop :=
  ∀ i j, i < j → ¬Arc (f i) (f j)

/-- The undirected graph on the positions of an ordered stream. -/
def flagGraph (f : Fin n → Flag F V) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ Arc (f i) (f j)) ∨ (j < i ∧ Arc (f j) (f i))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by simp at h⟩

/-- A witness against a guaranteed clique of order `t` in the source convention. -/
def Counterexample (s t n : ℕ) : Prop :=
  ∃ C : SimpleGraph (Fin n), C.IndepSetFree s ∧ C.CliqueFree t

end OrderedFlags
