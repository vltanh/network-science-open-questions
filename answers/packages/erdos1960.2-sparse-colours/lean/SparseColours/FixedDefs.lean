module

public import SparseColours.SurplusDefs
public import SparseColours.StatisticDefs
public import SparseColours.PeelDefs

/-! The leading contribution to failure with a fixed positive number of required errors. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Fixed

variable {V : Type} [Fintype V] {m : ℕ}

/-- Vertices incident to at least one edge. -/
def vertices (x : Multiset (Pair V)) : Finset V := univ.filter fun v => 0 < (star x v).card

/-- The largest set inducing minimum degree at least q. -/
def core (q : ℕ) (x : Multiset (Pair V)) : Finset V :=
  univ.filter fun v => ∃ S : Finset V, v ∈ S ∧ ∀ w ∈ S, q ≤ (star (insideSet S x) w).card

/-- Excess of the q-core, equal to zero for the empty core. -/
def coreExcess (q : ℕ) (x : Multiset (Pair V)) : ℕ :=
  (insideSet (core q x) x).card - (core q x).card

variable (q : ℕ) [NeZero q] (u : ℕ)

/-- A witness uses exactly k vertices, has minimum degree q or more on them,
and forces at least u monochromatic edges. -/
def witness (k : ℕ) (x : Multiset (Pair V)) : Prop :=
  (vertices x).card = k ∧ (∀ v ∈ vertices x, q ≤ (star x v).card) ∧ u ≤ opt q x

/-- Number of witnesses of excess a on k labels. Orders and orientations count. -/
def patterns (a k : ℕ) : ℕ :=
  (univ.filter fun ω : Fresh (Fin k) (k+a) => witness q u k (edgeBag ω)).card

/-- Possible excesses. The degree sum bounds the number of vertices by twice
the excess for q at least three. -/
def excesses : Set ℕ := {a | ∃ k ≤ 2*a, 0 < patterns q u a k}

def leastExcess : ℕ := sInf (excesses q u)

/-- A polynomial of the density from finite labelled graph counts. -/
def coefficient (a : ℕ) (d : ℝ) : ℝ :=
  ∑ k ∈ range (2*a+1),
    patterns q u a k * d^(k+a) / ((k.factorial:ℝ) * (k+a).factorial)

/-- Count witnesses in the edge sample by selecting their positions. -/
def copies (a : ℕ) (ω : Fresh V m) : ℝ :=
  ∑ k ∈ range (2*a+1), ∑ I ∈ univ.powersetCard (k+a),
    if witness q u k (I.val.map ω.val) then (1:ℝ) else 0

/-- Expected contribution from all minimum-excess witnesses before excluding overlaps. -/
def firstMoment (a n m : ℕ) : ℝ :=
  ∑ k ∈ range (2*a+1),
    (m.choose (k+a):ℝ) * ((n.choose k:ℝ) * patterns q u a k) /
      (((2:ℕ):ℝ)^(k+a) * (n.choose 2).descFactorial (k+a))

/-- Failure whose core is not a graph of the minimum possible excess. -/
def exceptional (a : ℕ) (x : Multiset (Pair V)) : ℝ :=
  if u ≤ opt q x ∧ coreExcess q x ≠ a then 1 else 0

/-- At a fixed budget the full leading term is given by finite graph counts.
The joint probability estimate controls the conditional structure on failure. -/
structure FixedBudget : Prop where
  minimum (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) :
    IsLeast (excesses q u) (leastExcess q u)
  positive (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) {d : ℝ} (hd : 0 < d) :
    0 < coefficient q u (leastExcess q u) d
  asymptotic (q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : ℕ) (hu : 1 ≤ u) :
    let a := leastExcess q u
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 8*m ≤ n →
      |(n:ℝ)^a * failureProb (Fin n) q (u-1) m - coefficient q u a (m/(n:ℝ))| ≤ C/n ∧
      avg (fun ω : Fresh (Fin n) m => exceptional q u a (edgeBag ω)) ≤ C/(n:ℝ)^(a+1)

end SparseColours.Fixed
