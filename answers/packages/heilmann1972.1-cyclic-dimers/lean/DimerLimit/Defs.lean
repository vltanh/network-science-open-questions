module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace DimerLimit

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

noncomputable def part (G : Edges V) (b : Finset V → ℝ) :=
  ∑ M ∈ ensemble G, mass b M

noncomputable def event (G : Edges V) (P : Edges V → Prop) : Finset (Edges V) := by
  classical
  exact (ensemble G).filter P

noncomputable def prob (G : Edges V) (b : Finset V → ℝ) (P : Edges V → Prop) :=
  (∑ M ∈ event G P, mass b M) / part G b

noncomputable def vacancy (G : Edges V) (b : Finset V → ℝ) (u : V) :=
  prob G b fun M => free M u

noncomputable def joint (G : Edges V) (b : Finset V → ℝ) (u v : V) :=
  prob G b fun M => free M u ∧ free M v

noncomputable def marginal (G : Edges V) (b : Finset V → ℝ) (e : Finset V) :=
  prob G b fun M => e ∈ M

end DimerLimit
