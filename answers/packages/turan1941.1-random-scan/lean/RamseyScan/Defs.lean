module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace RamseyScan

open Finset

variable {α : Type}

/-- Each colour has a family of forbidden monochromatic sets. -/
abbrev Family (α : Type) := Bool → Finset (Finset α)

def Mono (x : α → Bool) (c : Bool) (F : Finset α) : Prop :=
  ∀ v ∈ F, x v = c

/-- State before the visit at time t, given the initial and final colours. -/
def atTime (x : α → Bool) (τ : α → ℕ) (d : α → Bool) (t : ℕ) (v : α) : Bool :=
  if τ v < t then d v else x v

/-- A forbidden set of colour c containing v. -/
def Active (H : Family α) (x : α → Bool) (c : Bool) (v : α) : Prop :=
  ∃ F ∈ H c, v ∈ F ∧ Mono x c F

/-- Changing v from c would create a forbidden set of the other colour. -/
def Blocked (H : Family α) (x : α → Bool) (c : Bool) (v : α) : Prop :=
  ∃ F ∈ H (!c), v ∈ F ∧ ∀ w ∈ F, w ≠ v → x w = !c

/-- Integer ranks encode distinct visit times. T and P are exclusive cutoffs. -/
def Run (H : Family α) (x : α → Bool) (τ : α → ℕ) (P : ℕ) (d : α → Bool) : Prop :=
  ∀ v, d v ≠ x v ↔ τ v < P ∧ Active H (atTime x τ d (τ v)) (x v) v ∧
    ¬ Blocked H (atTime x τ d (τ v)) (x v) v

/-- Simultaneous updates at equal ranks, used below only with distinct ranks. -/
noncomputable def scan (H : Family α) (x : α → Bool) (τ : α → ℕ) : ℕ → α → Bool := by
  classical
  exact Nat.rec x fun t d v =>
    if τ v = t ∧ Active H d (x v) v ∧ ¬ Blocked H d (x v) v then !x v else d v

def Permanent (H : Family α) (τ : α → ℕ) (P : ℕ) : Prop :=
  ∀ i, ∀ F ∈ H i, ∃ v ∈ F, P ≤ τ v

/-- A retained root (none) and its labelled causes (some v). Blockers have type B. -/
structure Fragment (α : Type) where
  isFinal : Bool
  nodes : Finset (Option α)
  blockers : Finset (Option α)
  cells : Option α → Finset α

instance [Fintype α] [DecidableEq α] : Fintype (Fragment α) :=
  derive_fintype% _

def cutoff (τ : α → ℕ) (P : ℕ) (q : Option α) : ℕ := q.elim P τ

/-- Necessary tests that use the trajectory only through the early cutoff.
Every nonroot node has an earlier label than some parent of opposite type.
At a nonroot blocker the label of a changed pair must be present. -/
def Tests (H : Family α) (x : α → Bool) (τ : α → ℕ) (T P h : ℕ)
    (c : Bool) (early : α → Bool) (w : Fragment α) : Prop :=
  none ∈ w.nodes ∧ w.blockers ⊆ w.nodes ∧
  (if w.isFinal then none ∉ w.blockers ∧ #w.nodes < h
   else h ≤ #w.nodes ∧ #w.nodes < 2*h) ∧
  (∀ q ∉ w.nodes, w.cells q = ∅) ∧ Set.InjOn w.cells w.nodes ∧
  (∀ q ∈ w.nodes, q ∈ w.blockers →
    w.cells q ∈ H (!c) ∧
    (∀ v ∈ w.cells q, P ≤ τ v → x v = !c) ∧
    (∃ u ∈ w.cells q, ∃ v ∈ w.cells q, u ≠ v ∧
      T ≤ τ u ∧ T ≤ τ v ∧ x u = c ∧ x v = c) ∧
    (q ≠ none → ∀ v ∈ w.cells q, some v ∉ w.nodes → early v = !c)) ∧
  (∀ q ∈ w.nodes, q ∉ w.blockers →
    w.cells q ∈ H c ∧ Mono x c (w.cells q) ∧ Mono early c (w.cells q) ∧
    (q ≠ none ∨ w.isFinal = true →
      ∀ v ∈ w.cells q, some v ∉ w.nodes → τ v < cutoff τ P q →
      Blocked H (atTime x τ early (min T (τ v))) c v)) ∧
  ∀ v, some v ∈ w.nodes →
    v ∈ w.cells (some v) ∧ T ≤ τ v ∧ τ v < P ∧ x v = c ∧
    (∃ q ∈ w.nodes, v ∈ w.cells q ∧ τ v < cutoff τ P q ∧
      (some v ∈ w.blockers ↔ q ∉ w.blockers)) ∧
    (some v ∈ w.blockers → ∃ u ∈ w.cells (some v),
      some u ∈ w.nodes ∧ some u ∉ w.blockers ∧ τ u < τ v) ∧
    (∀ u ∈ w.cells (some v), some u ∈ w.nodes →
      (some u ∈ w.blockers ↔ some v ∈ w.blockers) → τ v ≤ τ u)

end RamseyScan
