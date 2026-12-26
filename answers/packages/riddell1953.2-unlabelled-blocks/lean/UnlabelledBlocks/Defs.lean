module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Vertex cuts, permutation cycles and the unlabelled graph count. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {G A : Type} [Group G] [Fintype G] [DecidableEq A] [MulAction G A]

/-- A finite orbit, used both for labelled graphs and for individual edges. -/
def copies (G : Type) [Group G] [Fintype G] [MulAction G A] (x : A) : Finset A :=
  univ.image fun g : G => g • x

/-- Select whole cycles avoiding every forbidden cut.
The cardinality is the coefficient of degree m in the orbit product. -/
def selections (g : G) (E : Finset A) (F : Finset (Finset A)) (m : ℕ) :
    Finset (Finset (Finset A)) :=
  let cycles := (E.image (copies (Subgroup.zpowers g))).filter fun O =>
    ∀ D ∈ F, Disjoint D O
  cycles.powerset.filter fun S => ∑ O ∈ S, #O = m

/-- Generating polynomial of admissible orbit unions. -/
def orbitProduct (g : G) (E : Finset A) (F : Finset (Finset A)) : Polynomial ℤ :=
  ∏ O ∈ E.image (copies (Subgroup.zpowers g)) with ∀ D ∈ F, Disjoint D O,
    (1 + Polynomial.X ^ #O)

/-- A family of potential edges meets all prescribed cuts. -/
def Hits (D : Finset (Finset A)) (X : Finset A) : Prop :=
  ∀ d ∈ D, ¬Disjoint d X

/-- Labelled simple graphs use two-element subsets as edges. -/
abbrev Graph (n : ℕ) := Finset (Finset (Fin n))

/-- All available edges of order n. -/
def pairs (n : ℕ) : Graph n := (univ : Finset (Fin n)).powersetCard 2

variable {n r m : ℕ}

/-- The complete cut between the two survivor classes. -/
def crossEdges (U V : Finset (Fin n)) : Graph n :=
  (U ×ˢ V).image fun p => {p.1, p.2}

/-- Deletion of fewer than r vertices followed by a nontrivial partition. -/
def cuts (n r : ℕ) : Finset (Graph n) :=
  {D | ∃ U V : Finset (Fin n), U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
    n < #U + #V + r ∧ crossEdges U V = D}

/-- The graph induced on a set of surviving vertices. -/
def onVertices (X : Graph n) (W : Finset (Fin n)) : SimpleGraph W where
  Adj i j := i ≠ j ∧ {i.val, j.val} ∈ X
  symm := by
    constructor
    rintro a b ⟨hne, he⟩
    exact ⟨hne.symm, by rw [pair_comm]; exact he⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectivity by vertex deletion. Use n > r in the enumeration. -/
def Survives (X : Graph n) (r : ℕ) : Prop :=
  ∀ W : Finset (Fin n), n < #W + r → (onVertices X W).Connected

/-- Number of distinct isomorphism classes, using vertex permutations. -/
def connectedCount (n m r : ℕ) : ℕ :=
  #((((pairs n).powersetCard m).filter fun X => Survives X r).image
    (copies (Equiv.Perm (Fin n))))

/-- Vertices moved by a permutation. -/
def moved (g : Equiv.Perm (Fin n)) : Finset (Fin n) := {x | g • x ≠ x}

/-- The pairs having both endpoints fixed. -/
def internal (g : Equiv.Perm (Fin n)) : Graph n :=
  (univ \ moved g).powersetCard 2

/-- All remaining pairs touch a moved vertex. -/
def external (g : Equiv.Perm (Fin n)) : Graph n :=
  pairs n \ internal g

/-- Orbits on pairs touching at least one moved vertex. -/
def outerCycles (g : Equiv.Perm (Fin n)) : Finset (Graph n) :=
  (external g).image (copies (Subgroup.zpowers g))

/-- Fixed labelled graphs in which every moved vertex has degree at least r. -/
def protectedGraphs (g : Equiv.Perm (Fin n)) (m r : ℕ) : Finset (Graph n) :=
  {X ∈ (pairs n).powersetCard m | g • X = X ∧ ∀ i ∈ moved g, r ≤ #{e ∈ X | i ∈ e}}

/-- Weight of all labelled graphs after dividing by n factorial. -/
def labelledWeight (n m : ℕ) : ℝ :=
  ((n.choose 2).choose m : ℝ) / n.factorial

/-- Truncated exponential polynomial in the connectivity exponent. -/
def partialExp (r : ℕ) (x : ℝ) := ∑ i ∈ range r, x ^ i / i.factorial

/-- Number of unlabelled r-connected graphs at fixed edge count, r positive. -/
def sizeCount (m r : ℕ) : ℕ :=
  ∑ v ∈ range (2 * m + 1) with r < v, connectedCount v m r

/-- Positive integer cycle sizes weight the internal vertices on each chain.
Admissible vectors for a simple subdivision are a subset of these assignments. -/
def chainAssignments {k : ℕ} (w : Fin (k + 1) → ℕ) (t : ℕ) :
    Finset (Fin (k + 1) → Fin (t + 1)) :=
  {a | ∑ i, w i * (a i).val = t}

/-- Two equal chains leave the remaining vertices on k+1 free chains. -/
def equalChainSum (k t : ℕ) : ℕ :=
  ∑ i ∈ range (t+1), if Even (t-i) then (i+k).choose k else 0

open Filter Topology

/-- Normalize the count at each order v using the common scale M and
the truncated exponential parameter L for the fixed size m. -/
def slice (r : ℕ) (M L : ℕ → ℝ) (m v : ℕ) : ℝ :=
  (connectedCount v m r : ℝ) / (M m * Real.exp (-partialExp r (L m)))

/-- Central approximation and tail hypotheses for summing over orders.
The weights q on W model the normalized local probabilities. -/
def OrderEstimate (r : ℕ) (M L : ℕ → ℝ) : Prop :=
  ∃ (W : ℕ → Finset ℕ) (q : ℕ → ℕ → ℝ) (ε : ℕ → ℝ),
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun m => ∑ v ∈ W m, q m v) atTop (𝓝 1) ∧
    Tendsto (fun m => ∑ v ∈ {v ∈ range (2*m+1) | r < v} \ W m,
      slice r M L m v) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, W m ⊆ {v ∈ range (2*m+1) | r < v} ∧
      ∀ v ∈ W m, |slice r M L m v - q m v| ≤ ε m * q m v

end

end UnlabelledBlocks
