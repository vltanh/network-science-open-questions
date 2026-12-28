module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkovRiffle

/-- Strict order of positions after sorting the bit word, breaking ties by input order. -/
def before (b : ℕ → Bool) (i j : ℕ) : Prop :=
  (b i = false ∧ b j = true) ∨ (b i = b j ∧ i < j)

/-- Membership in the cyclic interval starting at i and ending just before j. -/
def arc (lt : ℕ → ℕ → Prop) (i j k : ℕ) : Prop :=
  if lt i j then ¬lt k i ∧ lt k j else ¬lt k i ∨ lt k j

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

variable {Ω : Type} [Fintype Ω]

def Law.avg (P : Law Ω) (f : Ω → ℝ) := ∑ ω, P.p ω * f ω

/-- The weight of a rank interval of length r. -/
def weight (r : ℝ) := 1 / (r ^ 2 * Real.sqrt r)

/-- Scale of the local deficit at physical radius r. -/
def scale (r : ℝ) := Real.sqrt (r * Real.sqrt r)

/-- A selected portion of one oriented arc. Its length and mass are
measured in free positions. The event specifies the orientation used. -/
structure Selection (Ω : Type) where
  use : Ω → Prop
  len : Ω → ℝ
  mass : Ω → ℝ

def Selection.prob (Y : Selection Ω) (P : Law Ω) :=
  P.avg fun ω => if Y.use ω then 1 else 0

def Selection.cost (Y : Selection Ω) (P : Law Ω) (m : ℝ) :=
  P.avg fun ω => if Y.use ω then
    (weight (Y.len ω) + weight (m - Y.len ω)) * (Y.mass ω) ^ 2 else 0

/-- Input length r, total signed mass s, sum of squares B and moment constant K. -/
structure Bounds (P : Law Ω) (Y : Selection Ω) (r s B K : ℝ) : Prop where
  nonneg : 0 ≤ B
  len : ∀ ω, Y.use ω → 1 ≤ Y.len ω ∧ Y.len ω ≤ r
  point : ∀ ω, Y.use ω → (Y.mass ω) ^ 2 ≤ r * B
  second : P.avg (fun ω => (Y.mass ω - s / 2) ^ 2) ≤ K * B
  eighth : P.avg (fun ω => (Y.len ω - r / 2) ^ 8) ≤ K * r ^ 4

def err (r B K : ℝ) := (312 + 2 * 100 ^ 8) * K * weight r * B

/-- An energy term is paired with a potential of weight c. -/
def potential (E W c : ℝ) := E + c * W

end MarkovRiffle
