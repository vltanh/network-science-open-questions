module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A uniform fixed-edge graph and a component profile.
The labels of the components are auxiliary. Repeated size and edge pairs may
be permuted without changing the profile. -/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {I : Type} {n : ℕ}

/-- The graphs on the labels 0 through n−1 with exactly m edges. -/
def graphs (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => G.edgeSet.ncard = m)

/-- Probability of an event under the uniform law at fixed edge count. -/
def prob (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ((graphs n m).filter P).card / ((graphs n m).card : ℝ)

/-- The entry of a component is its vertex count and edge count. -/
def entry (G : SimpleGraph (Fin n)) (c : G.ConnectedComponent) : ℕ × ℕ :=
  (c.supp.ncard, c.toSimpleGraph.edgeSet.ncard)

/-- The entries indexed by I list every component exactly once. -/
def profile (k e : I → ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : I ≃ G.ConnectedComponent, ∀ i, entry G (f i) = (k i, e i)

/-- The multiplicity of an entry in the prescribed list. -/
def multiplicity (k e : I → ℕ) (p : ℕ × ℕ) : ℕ :=
  Nat.card {i // (k i, e i) = p}

/-- Product of the factorials of the multiplicities of equal entries. -/
def repeats [Fintype I] (k e : I → ℕ) : ℕ :=
  ∏ p ∈ univ.image (fun i => (k i, e i)), Nat.factorial (multiplicity k e p)

/-- Number of connected labelled simple graphs with given vertex and edge counts. -/
def connectedCount (k e : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin k) // G.Connected ∧ G.edgeSet.ncard = e}

/-- The largest component has order at most b. -/
def bounded (b : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ c : G.ConnectedComponent, c.supp.ncard ≤ b

/-- A weight on graphs obtained by summing over an event. -/
def mass (n m : ℕ) (w : SimpleGraph (Fin n) → ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G ∈ (graphs n m).filter P, w G

/-- Probability under a reweighting of the uniform law. -/
def tilted (n m : ℕ) (w : SimpleGraph (Fin n) → ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  mass n m w P / mass n m w (fun _ => True)

end FixedEdges
