module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-! Breadth-first discovery in a random net. Vertices enter the queue in order
of discovery. A draw either finds a new vertex or consumes a line with no discovery. -/

@[expose] public section

namespace NetAccuracy

open Finset
open scoped BigOperators

/-- A sequence of independent uniform tickets for the full and reduced nets.
The full net has n+1 vertices and the reduced net has n. -/
abbrev Tape (n m : ℕ) := Fin m → Fin (n * (n + 1))

/-- The full net has n-k unseen vertices when k nonseeds have been discovered. -/
def large (n k : ℕ) := (n - k) * n

/-- The reduced net has n-1-k unseen vertices. -/
def small (n k : ℕ) := (n - 1 - k) * (n + 1)

/-- The threshold determines whether a draw finds a new vertex. -/
def step (g : ℕ → ℕ) (k u : ℕ) := if u < g k then k + 1 else k

variable {n m : ℕ}

/-- Total nonseed discoveries by a given draw. The process stays put at the end
of the tape. -/
def visits (g : ℕ → ℕ) (w : Tape n m) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if h : j < m then step g (visits g w j) (w ⟨j, h⟩).val else visits g w j

/-- Outdegrees are listed in discovery order, starting with the seed.
The budget is the total number of lines out of the first r vertices. -/
def budget (d : Fin (n+1) → ℕ) (r : ℕ) : ℕ :=
  ∑ i, if i.val < r then d i else 0

/-- The breadth-first count through a given depth, including the seed. -/
def reached (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => 1 + x (budget d (reached d x t))

/-- Number of draws used to determine the next breadth-first count. -/
def used (d : Fin (n+1) → ℕ) (x : ℕ → ℕ) (t : ℕ) := budget d (reached d x t)

/-- The expected number reached for the indicated discovery thresholds,
averaging over uniform discovery order and independent tickets. -/
noncomputable def expected (g : ℕ → ℕ) (d : Fin (n+1) → ℕ) (t : ℕ) : ℝ :=
  𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
    (reached (d ∘ σ) (visits g w) t : ℝ)

/-- Expected number reached in the full net. -/
noncomputable def mean (d : Fin (n+1) → ℕ) (t : ℕ) := expected (large n) d t

/-- Average outdegree. -/
noncomputable def density (d : Fin (n+1) → ℕ) : ℝ := 𝔼 i, (d i : ℝ)

/-- Probability of avoiding a given target in one uniform draw. -/
noncomputable def avoid (n : ℕ) : ℝ := (n : ℝ) / (n + 1)

/-- One step of the scalar recurrence on expected counts. -/
noncomputable def update (n : ℕ) (a x : ℝ) :=
  (n : ℝ) + 1 - n * Real.exp (Real.log (avoid n) * (a * x))

/-- The scalar approximation starts with the seed. -/
noncomputable def prediction (n : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => update n a (prediction n a t)

/-- Mean count missed in the next layer, written using the reduced net. -/
noncomputable def missed (d : Fin (n+1) → ℕ) (t : ℕ) : ℝ :=
  𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
    n * avoid n ^ used (d ∘ σ) (visits (small n) w) t


/-- Ordinary line destinations, sampled from the full population. The seed has
label zero and remains in the occupied set throughout. -/
def occupied (u : Fin m → Fin (n+1)) : ℕ → Finset (Fin (n+1))
  | 0 => {0}
  | j+1 => if h : j < m then insert (u ⟨j, h⟩) (occupied u j) else occupied u j

/-- The number of nonseed labels seen on the first j lines. -/
def discoveries (u : Fin m → Fin (n+1)) (j : ℕ) := (occupied u j).card - 1

/-- Number of vertices with a choice of more than one outgoing line. -/
def hubs (d : Fin (n+1) → ℕ) := #{i | 1 < d i}


/-- Mean number of distinct nonseed targets in j independent draws. -/
noncomputable def occupancy (n j : ℕ) : ℝ := n * (1 - avoid n ^ j)

/-- Both the degree prefix and its occupancy stay above the diagonal with
a margin whenever the prefix has nearly its mean number of lines. -/
def Margin (n K R : ℕ) (a δ : ℝ) : Prop :=
  ∀ j ∈ Icc K R, ∀ b : ℕ, a * j - δ * j ≤ (b : ℝ) →
    (1+2*δ) * j ≤ occupancy n b

end NetAccuracy
