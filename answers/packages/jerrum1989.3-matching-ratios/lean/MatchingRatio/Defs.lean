module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Finset V)

def Pairs (G : Edges V) : Prop := ∀ e ∈ G, #e = 2

def Matching (M : Edges V) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ u ∈ e, u ∈ f → e = f

def free (M : Edges V) (u : V) : Prop := ∀ e ∈ M, u ∉ e

def inside (M : Edges V) (S : Finset V) : Edges V :=
  M.filter fun e => e ⊆ S

def Closed (G : Edges V) (S : Finset V) : Prop :=
  ∀ e ∈ G, ∀ u ∈ e, u ∈ S → e ⊆ S

def covered (M : Edges V) := M.biUnion id

noncomputable def ensemble (G : Edges V) : Finset (Edges V) := by
  classical
  exact G.powerset.filter Matching

noncomputable def mass (b : Finset V → ℝ) (M : Edges V) := ∏ e ∈ M, b e

/-- Matchings whose set of uncovered vertices is exactly A. -/
noncomputable def states (G : Edges V) (A : Finset V) : Finset (Edges V) := by
  classical
  exact (ensemble G).filter (fun M => ∀ u, free M u ↔ u ∈ A)

noncomputable def Z (G : Edges V) (b : Finset V → ℝ) (A : Finset V) :=
  ∑ M ∈ states G A, mass b M

noncomputable def wt (G : Edges V) (b : Finset V → ℝ) (M : Edges V) :=
  mass b M / Z G b ∅

noncomputable def ratio (G : Edges V) (b : Finset V → ℝ) (A : Finset V) :=
  ∑ M ∈ states G A, wt G b M

noncomputable def C (G : Edges V) (b : Finset V → ℝ) (u v : V) := ratio G b {u,v}

noncomputable def height [Fintype V] (G : Edges V) (b : Finset V → ℝ) (u : V) :=
  univ.sup' ⟨u,mem_univ u⟩ (C G b u)

structure Model (G : Edges V) (b : Finset V → ℝ) (K : ℝ) : Prop where
  graph : Pairs G
  one : 1 ≤ K
  lower : ∀ e ∈ G, 1 ≤ b e
  upper : ∀ e ∈ G, b e ≤ K
  perfect : 0 < Z G b ∅

end MatchingRatio
