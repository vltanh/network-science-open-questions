module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ForcedGraph

/-- The Erdős–Gallai inequalities with positions starting at zero. -/
def EG (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ j ≤ n, (∑ i ∈ range j, d i) ≤
    j * (j - 1) + ∑ i ∈ Ico j n, min j (d i)

/-- A rank test using the low entries as column capacities. -/
def Fits (d : ℕ → ℕ) (n h j : ℕ) : Prop :=
  (∑ i ∈ range j, d i) ≤ j * (h - 1) + ∑ i ∈ Ico h n, min j (d i)

/-- A greedy cut separates consecutive
blocks only if their combined weight would exceed the limit. -/
def packed (w : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => w < x + y ∧ packed w (y :: t)

/-- Validity on an induced set of positions. Each state selects the
outgoing addresses where a binary constraint is required. -/
def Good {V Q : Type} (allow : V → Q → Prop) (out : V → Q → V → Prop)
    (test : V → Q → V → Q → Prop) (U : Finset V) (f : V → Q) : Prop :=
  ∀ i ∈ U, allow i (f i) ∧ ∀ j ∈ U, out i (f i) j → test i (f i) j (f j)

/-- Forbid an address across the cut and check both directions of
constraints against the assigned separator. -/
def narrow {V Q : Type} (allow : V → Q → Prop) (out : V → Q → V → Prop)
    (test : V → Q → V → Q → Prop) (S T : Finset V) (s : V → Q) (i : V) (q : Q) :=
  allow i q ∧ (∀ j ∈ T, ¬ out i q j) ∧
    ∀ j ∈ S, (out i q j → test i q j (s j)) ∧ (out j (s j) i → test j (s j) i q)

/-- No requested address goes from the left side to the right. -/
def Avoid {V Q : Type} (out : V → Q → V → Prop) (L R : Finset V) (f : V → Q) :=
  ∀ i ∈ L, ∀ j ∈ R, ¬ out i (f i) j

end ForcedGraph
