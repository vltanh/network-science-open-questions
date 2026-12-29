module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN PROCESS DEFINITIONS
namespace LateClique

variable {V : Type}

abbrev Graph (V : Type) := V → V → Prop

def emptyGraph : Graph V := fun _ _ => False

/-- Addition of an undirected edge, presented by either ordered pair. -/
def link (G : Graph V) (x y : V) : Graph V := fun v w =>
  G v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x)

def Simple (G : Graph V) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def separated (G : Graph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, ¬ G x y

/-- A nontrivial cut without an edge. -/
def disconnected (G : Graph V) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ (∃ v, v ∉ S) ∧ separated G S

variable [Fintype V]

def neighbors (G : Graph V) (v : V) := univ.filter (G v)

def deg (G : Graph V) (v : V) := #(neighbors G v)

def regular (d : ℕ) (G : Graph V) : Prop := ∀ v, deg G v = d

/-- The vertices of U that still have positive deficit. -/
def active (d : ℕ) (U : Finset V) (G : Graph V) := U.filter fun v => deg G v < d

/-- Every permissible undirected edge occurs in both orientations. -/
def options (d : ℕ) (U : Finset V) (G : Graph V) :=
  ((active d U G) ×ˢ (active d U G)).filter fun p => p.1 ≠ p.2 ∧ ¬ G p.1 p.2

/-- Expectation of a payoff after t steps of the random d-process.
A stopped graph stays fixed for all remaining steps. -/
def run (d : ℕ) (f : Graph V → ℝ) : ℕ → Graph V → ℝ
  | 0, G => f G
  | t+1, G =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G, run d f t (link G p.1 p.2)) / #(options d univ G)
    else run d f t G

def indicator (E : Graph V → Prop) (G : Graph V) : ℝ := if E G then 1 else 0

/-- Terminal event probability. The horizon is the maximum possible number of edges. -/
def process (d : ℕ) (E : Graph V → Prop) : ℝ :=
  run d (indicator E) (d * Fintype.card V / 2) emptyGraph

def finish (n d : ℕ) : ℝ := process (V := Fin n) d (regular d)

def joint (n d : ℕ) : ℝ :=
  process (V := Fin n) d (fun G => regular d G ∧ disconnected G)

/-- Probability of a disconnected outcome given a regular finish, when finish is positive. -/
def conditional (n d : ℕ) : ℝ := joint n d / finish n d

/-- A simple partial graph confined to U with the required degree bound. -/
structure Valid (d : ℕ) (U : Finset V) (G : Graph V) : Prop where
  simple : Simple G
  inside : ∀ x y, G x y → x ∈ U
  bound : ∀ v, deg G v ≤ d

def deficit (d : ℕ) (U : Finset V) (G : Graph V) : ℕ :=
  ∑ v ∈ U, (d - deg G v)

/-- All vertices of U are saturated while all other vertices are untouched. -/
def prepared (d : ℕ) (U : Finset V) (G : Graph V) : Prop :=
  Valid d U G ∧ deficit d U G = 0

end LateClique
-- END PROCESS DEFINITIONS

-- BEGIN EXPOSURE DEFINITIONS
namespace LateClique

variable {V : Type} [Fintype V]

/-- Probability that a Poisson variable of mean x is less than r, for x nonnegative. -/
def poisson (r : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ range r, x^i / i.factorial

def ratio (d : ℕ) (G : Graph V) : ℝ :=
  (2:ℕ)*(#(active d univ G):ℝ) / #(options d univ G)

def stepSize (d : ℕ) (G : Graph V) : ℝ :=
  ratio d G + (4:ℕ)*(ratio d G)^2

/-- Remaining Poisson mass for the vertices with residual degree greater than b. -/
def mass (d b : ℕ) (G : Graph V) (x : ℝ) : ℝ :=
  ∑ v, poisson (d - deg G v - b) x

/-- Stopped expectation at a step horizon or before exceeding the remaining exposure. -/
def observe (d : ℕ) (f : Graph V → ℝ → ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, x => f G x
  | t+1, G, x =>
    if (options d univ G).Nonempty ∧ stepSize d G ≤ x then
      (∑ p ∈ options d univ G,
        observe d f t (link G p.1 p.2) (x-stepSize d G)) / #(options d univ G)
    else f G x

end LateClique
-- END EXPOSURE DEFINITIONS

-- BEGIN COMPONENT LAW DEFINITIONS
namespace LateClique

/-- The even exterior volumes for the fixed degree. -/
def evenOrders (d : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {m | Even (d*m)}

def leftSide (k m : ℕ) : Finset (Fin k ⊕ Fin m) :=
  univ.image Sum.inl

def costScale (d n : ℕ) : ℝ := n * (Real.log n)^(d-1)

end LateClique
-- END COMPONENT LAW DEFINITIONS

-- BEGIN CYCLE DEFINITIONS
namespace LastCycles

open LateClique

variable {V : Type} [Fintype V]

/-- A rooted orientation of a simple cycle, permitting chords. -/
def around (l : ℕ) (G : Graph V) (f : Fin l ↪ V) : Prop :=
  ∀ w, G (f w) (f (finRotate l w))

def roots (l : ℕ) (G : Graph V) := univ.filter (around l G)

/-- Each unoriented cycle of length at least three has two orientations per root. -/
def cycles (l : ℕ) (G : Graph V) : ℝ := (#(roots l G):ℝ) / ((2:ℕ)*l:ℕ)

/-- Stop at the first state reaching exposure S, or at the terminal graph. -/
def runTo (d : ℕ) (f : Graph V → ℝ) (S : ℝ) : ℕ → Graph V → ℝ → ℝ
  | 0, G, _ => f G
  | t+1, G, x =>
    if (options d univ G).Nonempty ∧ x < S then
      (∑ p ∈ options d univ G, runTo d f S t (link G p.1 p.2) (x + stepSize d G)) /
        #(options d univ G)
    else f G

def finalMoment (d l r n : ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => cycles l G ^ r) (d*n/2) emptyGraph

def earlyMoment (d l r n : ℕ) (S : ℝ) : ℝ :=
  runTo d (fun G : Graph (Fin n) => cycles l G ^ r) S (d*n/2) emptyGraph 0

def regularMoment (d l r n : ℕ) : ℝ :=
  run d (fun G : Graph (Fin n) => cycles l G ^ r * indicator (regular d) G)
    (d*n/2) emptyGraph / finish n d

end LastCycles
-- END CYCLE DEFINITIONS

open LateClique LastCycles
open scoped Classical

namespace LastCyclesChallenge

theorem boundedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, finalMoment d l r n ≤ C := by sorry

theorem lateMean (d l : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ finalMoment d l 1 n - earlyMoment d l 1 n S ∧
        finalMoment d l 1 n - earlyMoment d l 1 n S ≤ C / (1+(S:ℝ))^(l-1) := by sorry

theorem lateMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop,
      |finalMoment d l r n - earlyMoment d l r n S| ≤ ε := by sorry

theorem conditionedMoments (d l r : ℕ) (hd : 2 ≤ d) (hl : 3 ≤ l) :
    Filter.Tendsto (fun n => regularMoment d l r n - finalMoment d l r n)
      (evenOrders d) (nhds 0) := by sorry

end LastCyclesChallenge
