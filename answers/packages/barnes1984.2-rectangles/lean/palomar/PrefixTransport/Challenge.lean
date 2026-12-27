module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# A short proof for rectangle-bounded Monge transportation

The residual rule for consecutive row groups has a cumulative form.
Its output dominates every prefix-bounded table. Under the cap conditions
it is nonnegative, solves every feasible instance with a Monge reward,
and detects infeasibility. Large supplies and demands test the cap
conditions in the absence of a feasibility assumption.
-/

@[expose] public section
open Finset
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PrefixTransport

abbrev Table := ℕ → ℕ → ℝ

/-- The cells use indices i < m, j < n. The rows from g i to i
    belong to the same consecutive group, beginning at g i. -/
structure Problem where
  m : ℕ
  n : ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  g : ℕ → ℕ
  first : ∀ i, g i ≤ i
  same : ∀ i < m, ∀ r, g i ≤ r → r ≤ i → g r = g i
  cap : Table

def row (x : Table) (i n : ℕ) : ℝ := ∑ j ∈ range n, x i j

def col (x : Table) (m j : ℕ) : ℝ := ∑ i ∈ range m, x i j

/-- Sum on the first i rows and first j columns. -/
def total (x : Table) (i j : ℕ) : ℝ := ∑ r ∈ range i, row x r j

def slab (x : Table) (g i j : ℕ) : ℝ := ∑ r ∈ Ico g i, row x r j

/-- Group prefix bounds through the given cell, inclusive. -/
def Caps (P : Problem) (x : Table) : Prop :=
  ∀ i < P.m, ∀ j < P.n, slab x (P.g i) (i + 1) (j + 1) ≤ P.cap i j

def Nonnegative (P : Problem) (x : Table) : Prop :=
  ∀ i < P.m, ∀ j < P.n, 0 ≤ x i j

def Margins (P : Problem) (x : Table) : Prop :=
  (∀ i < P.m, row x i P.n = P.a i) ∧ (∀ j < P.n, col x P.m j = P.b j)

def Feasible (P : Problem) (x : Table) : Prop :=
  Nonnegative P x ∧ Margins P x ∧ Caps P x

/-- Upper bounds on the partially filled rows and columns. -/
def Upper (P : Problem) (x : Table) : Prop :=
  (∀ i < P.m, ∀ j < P.n, row x i (j + 1) ≤ P.a i) ∧
  (∀ i < P.m, ∀ j < P.n, col x (i + 1) j ≤ P.b j) ∧ Caps P x

def Supplies (P : Problem) : Prop :=
  (∀ i < P.m, 0 ≤ P.a i) ∧ (∀ j < P.n, 0 ≤ P.b j)

def Balanced (P : Problem) : Prop :=
  (∑ i ∈ range P.m, P.a i) = ∑ j ∈ range P.n, P.b j

/-- Nonnegative monotone supermodular caps within each group. -/
def Regular (P : Problem) : Prop :=
  (∀ i < P.m, ∀ j < P.n, 0 ≤ P.cap i j) ∧
  (∀ i < P.m, ∀ r, P.g i ≤ r → r ≤ i → ∀ j < P.n, ∀ s ≤ j, P.cap r s ≤ P.cap i j) ∧
  (∀ i < P.m, ∀ r, P.g i ≤ r → r < i → ∀ j < P.n, ∀ s < j,
    P.cap r j + P.cap i s ≤ P.cap r s + P.cap i j)

/-- The residual rule in (3.6a) and (3.6b). The used part of the
    group rectangle consists of the preceding rows and the current
    row strictly to the left. -/
def Greedy (P : Problem) (x : Table) : Prop :=
  ∀ i < P.m, ∀ j < P.n,
    x i j = min (P.a i - row x i j) (min (P.b j - col x i j)
      (P.cap i j - (slab x (P.g i) i (j + 1) + row x i j)))

/-- Greedy rule in cumulative coordinates. The first argument
    counts rows and the second counts columns. -/
def Recurrence (P : Problem) (F : Table) : Prop :=
  (∀ j, F 0 j = 0) ∧ (∀ i, F i 0 = 0) ∧
  ∀ i < P.m, ∀ j < P.n,
    F (i + 1) (j + 1) = min (F i (j + 1) + P.a i)
      (min (F (i + 1) j + P.b j) (F (P.g i) (j + 1) + P.cap i j))

def Dominates (P : Problem) (x y : Table) : Prop :=
  ∀ i ≤ P.m, ∀ j ≤ P.n, total y i j ≤ total x i j

def Monge (P : Problem) (c : Table) : Prop :=
  ∀ i < P.m, ∀ r < i, ∀ j < P.n, ∀ s < j,
    c r j + c i s ≤ c r s + c i j

def value (P : Problem) (c x : Table) : ℝ :=
  ∑ i ∈ range P.m, ∑ j ∈ range P.n, c i j * x i j

def Large (P : Problem) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ i < P.m, ∀ j < P.n, P.cap i j ≤ K) ∧
  (∀ i < P.m, K < P.a i) ∧ (∀ j < P.n, P.m * K < P.b j)

end PrefixTransport
-- END SHARED DEFINITIONS

open PrefixTransport

namespace PrefixTransportChallenge

theorem cumulative (P : Problem) :
    (∃ x, Greedy P x) ∧ ∀ x, Greedy P x ↔ Recurrence P (total x) := by sorry

theorem greatest (P : Problem) (x : Table) (hx : Greedy P x) :
    Upper P x ∧ ∀ y, Upper P y → Dominates P x y := by sorry

theorem nonnegative (P : Problem) (x : Table) (hx : Greedy P x)
    (ha : Supplies P) (hc : Regular P) : Nonnegative P x := by sorry

theorem feasibility (P : Problem) (x : Table) (hx : Greedy P x)
    (ha : Supplies P) (hc : Regular P) (hb : Balanced P) :
    ((∃ y, Feasible P y) ↔ Feasible P x) ∧
    (Feasible P x ↔ total x P.m P.n = ∑ i ∈ range P.m, P.a i) := by sorry

theorem gap (P : Problem) (x y c : Table) (hx : Margins P x) (hy : Margins P y) :
    value P c x - value P c y =
      ∑ i ∈ range P.m, ∑ j ∈ range P.n,
        (c i j + c (i + 1) (j + 1) - c i (j + 1) - c (i + 1) j) *
        (total x (i + 1) (j + 1) - total y (i + 1) (j + 1)) := by sorry

theorem optimal (P : Problem) (x y c : Table) (hx : Greedy P x)
    (hy : Feasible P y) (hc : Regular P) (hm : Monge P c) :
    Feasible P x ∧ Dominates P x y ∧ value P c y ≤ value P c x := by sorry

theorem largeTest (P : Problem) (x : Table) (K : ℝ) (hx : Greedy P x)
    (hk : Large P K) : Nonnegative P x ↔ Regular P := by sorry

end PrefixTransportChallenge
