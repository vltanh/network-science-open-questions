module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Function Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DeficiencyTime

def first (d m : ℕ) (D : ℕ → ℕ) : Prop :=
  d < D m ∧ ∀ j, j < m → D j ≤ d

def hit (d m : ℕ) (D : ℕ → ℕ) (x : ℝ) : ℝ :=
  if first d m D then x else 0

def exposed (d after before : ℕ) (x : ℝ) : ℝ :=
  if d < after ∧ before ≤ d then x else 0

/-- For a cubic loop, b is the degree at the far end of its remaining path. -/
def remaining (loop : Bool) (a b : ℕ) : ℕ :=
  if loop then
    if a = 3 then b - 4 else (a - 5) + (b - 3)
  else (a - 4) + (b - 4)

def loss (loop : Bool) (a b : ℕ) : ℕ :=
  (a - 3) + (b - 3) - remaining loop a b

/-- Mark a position in a path with i internal vertices. -/
def markedSum (F : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ a ∈ range (i+1), F a (i-a)

/-- Applying an Euler derivative to the tree and pole factors. -/
def derivatives (u : ℝ) (C : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, k => C a k
  | n+1, a, k => a * derivatives u C n a (k+1) +
      (u+k) * derivatives u C n (a+1) (k+2)

/-- One branch of the binary tree in a retained kernel neighborhood. -/
def arm (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (2 * arm q n - (arm q n)^2) / (2-q)

def below {I : Type} (x a : I → ℕ) : ℝ :=
  if ∀ i, x i ≤ a i then 1 else 0

def cap (a x : ℕ) : ℝ := (min x (a+1) : ℕ)

end DeficiencyTime
-- END SHARED DEFINITIONS
