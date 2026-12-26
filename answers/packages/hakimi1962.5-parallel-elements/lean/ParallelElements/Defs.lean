module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
namespace ParallelElements

abbrev Net (V : Type*) := V → V → ℕ

variable {V : Type*} [DecidableEq V]

/-- A symmetric matrix of multiplicities with zero diagonal on S. -/
def Legal (S : Finset V) (g : Net V) : Prop :=
  ∀ x ∈ S, g x x = 0 ∧ ∀ y ∈ S, g x y = g y x

def Realizes (d : V → ℕ) (S : Finset V) (g : Net V) : Prop :=
  Legal S g ∧ ∀ x ∈ S, (∑ y ∈ S, g x y) = d x

/-- Incidence counts include both endpoint orders. -/
def mass (S : Finset V) (f : Net V) : ℕ := ∑ x ∈ S, ∑ y ∈ S, f x y

def singles (S : Finset V) (g : Net V) : ℕ :=
  mass S fun x y ↦ if g x y = 1 then 1 else 0

def parallels (S : Finset V) (g : Net V) : ℕ :=
  mass S fun x y ↦ if 2 ≤ g x y then g x y else 0

def FewSingles (d : V → ℕ) (S : Finset V) (t : ℕ) : Prop :=
  ∃ g, Realizes d S g ∧ singles S g ≤ 2*t

def FewParallels (d : V → ℕ) (S : Finset V) (t : ℕ) : Prop :=
  ∃ g, Realizes d S g ∧ parallels S g ≤ 2*t

/-- Numerical test for a loopless multigraph of b edges, allowing zero degrees. -/
def Layer (d : V → ℕ) (S : Finset V) (b : ℕ) : Prop :=
  (∑ x ∈ S, d x) = 2*b ∧ ∀ x ∈ S, d x ≤ b

def leaves (d : V → ℕ) (S : Finset V) : ℕ := (S.filter fun x ↦ d x = 1).card

def peak (d : V → ℕ) (S : Finset V) : ℕ := (S.filter fun x ↦ 2 ≤ d x).sup d

def floorCount (d : V → ℕ) (S : Finset V) (m : ℕ) : ℕ :=
  max ((leaves d S+1)/2) (peak d S + leaves d S - m)

/-- A simple undirected graph reserving the pairs that may carry repeated edges. -/
def Mask (S : Finset V) (H : V → V → Bool) : Prop :=
  ∀ x ∈ S, H x x = false ∧ ∀ y ∈ S, H x y = H y x

/-- No nonempty degree-preserving exchange of disjoint subgraphs using
at most two copies per pair, supported inside H. -/
def Rigid (S : Finset V) (H : V → V → Bool) : Prop :=
  ∀ r s : Net V, Legal S r → Legal S s →
    (∀ x ∈ S, (∑ y ∈ S, r x y) = ∑ y ∈ S, s x y) →
    (∀ x ∈ S, ∀ y ∈ S, r x y ≤ 2 ∧ s x y ≤ 2 ∧ (r x y = 0 ∨ s x y = 0) ∧
      (H x y = false → r x y = 0 ∧ s x y = 0)) →
    ∀ x ∈ S, ∀ y ∈ S, r x y = 0

/-- The labels split into centers and summands. Each center has exactly
two summands and its label is their sum. -/
def Paired (T : Finset ℕ) (q : ℕ) : Prop :=
  ∃ L C : Finset ℕ, T = L ∪ C ∧ Disjoint L C ∧ C.card = q ∧
    ∃ f : ℕ → ℕ, (∀ x ∈ L, f x ∈ C) ∧ ∀ z ∈ C,
      (L.filter fun x ↦ f x = z).card = 2 ∧ (∑ x ∈ L.filter (fun x ↦ f x = z), x) = z

def lower (x i : ℕ) : ℕ := (x - 3*(x%2) - 2*i + 5)/6

def upper (x j : ℕ) : ℕ := min ((x - 3*(x%2))/6) ((j - x%2)/2)

/-- Aggregate feasibility for the lower and upper endpoints at parameter z. -/
def Window (S : Finset V) (l u δ : V → ℕ) (r ε z : ℕ) : Prop :=
  (∀ x ∈ S, δ x ≤ z ∧ z - l x ≤ min (u x) (z - δ x)) ∧
  r + (∑ x ∈ S, (z - l x)) ≤ ε + 2*z ∧
  ε + 2*z ≤ r + ∑ x ∈ S, min (u x) (z - δ x)

end ParallelElements
