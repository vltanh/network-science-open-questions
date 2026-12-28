module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace BisectionBounds

abbrev Vec := ℕ → ℝ
abbrev Energy := Vec → ℝ

def inn (n : ℕ) (x y : Vec) : ℝ := ∑ i ∈ range n, x i * y i

def len (n : ℕ) (x : Vec) : ℝ := ∑ i ∈ range n, x i ^ 2

def diagonal (n : ℕ) (d x : Vec) : ℝ := ∑ i ∈ range n, d i * x i ^ 2

def Balanced (n : ℕ) (s : Vec) : Prop :=
  (∀ j < n, s j ^ 2 = 1) ∧ ∑ j ∈ range n, s j = 0

def Circle (n : ℕ) (x y : Vec) : Prop :=
  (∀ j < n, x j ^ 2 + y j ^ 2 = 1) ∧
  (∑ j ∈ range n, x j = 0) ∧ ∑ j ∈ range n, y j = 0

/-- Energy expansion and Parseval identities for a shifted eigenbasis. -/
structure Frame (n : ℕ) (E : Energy) where
  d : Vec
  u : ℕ → Vec
  val : Vec
  trace : ∑ i ∈ range n, d i = 0
  unit : ∀ i < n, len n (u i) = 1
  parseval : ∀ x, ∑ i ∈ range n, (inn n (u i) x) ^ 2 = len n x
  spectral : ∀ x, ∑ i ∈ range n, val i * (inn n (u i) x) ^ 2 =
    E x + diagonal n d x

/-- The scaled row total is n times the sum of the two active entries.
The existential sign selects a witness for the maximum row cap. -/
def Rows {n : ℕ} {E : Energy} (F : Frame n E) (z : Vec) : Prop :=
  (∀ i < n, 0 ≤ z i ∧ z i ≤ n ∧ ∃ s, Balanced n s ∧
    z i ≤ (inn n (F.u i) 1) ^ 2 + (inn n (F.u i) s) ^ 2) ∧
  ∑ i ∈ range n, z i = 2 * (n : ℝ)

/-- Equal split of the row totals in the original scale, with both prefix caps. -/
def Split {n : ℕ} {E : Energy} (F : Frame n E) (w : Vec) : Prop :=
  (∀ i < n, 0 ≤ w i ∧ 2 * w i ≤ 1 ∧ ∃ s, Balanced n s ∧
    2 * n * w i ≤ (inn n (F.u i) 1 + inn n (F.u i) s) ^ 2 ∧
    2 * n * w i ≤ (inn n (F.u i) 1) ^ 2 + (inn n (F.u i) s) ^ 2) ∧
  ∑ i ∈ range n, w i = 1

/-- B is at most the supremum of the full row LP minima. -/
def BelowRows (n : ℕ) (E : Energy) (B : ℝ) : Prop :=
  ∀ T : ℝ, (∀ F : Frame n E, ∃ z, Rows F z ∧
    ∑ i ∈ range n, F.val i * z i ≤ T) → 4 * B ≤ T

/-- B dominates the optimized eigenvalue-only bound in variational form. -/
def AbovePair (n : ℕ) (E : Energy) (B : ℝ) : Prop :=
  ∀ (d : Vec) (Q : ℝ), (∑ i ∈ range n, d i = 0) →
    (∀ x y, len n x = 1 → len n y = 1 → inn n x y = 0 →
      Q ≤ E x + diagonal n d x + (E y + diagonal n d y)) →
    (n : ℝ) * Q ≤ 4 * B

/-- A graph with t undirected edges in arbitrary reference orientations. -/
structure Edges where
  t : ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ

def energy (G : Edges) (x : Vec) : ℝ :=
  ∑ e ∈ range G.t, (x (G.src e) - x (G.dst e)) ^ 2

/-- Signed unit flows from each vertex to every vertex.
Both directions count toward the load 2C. -/
def Routed (n : ℕ) (G : Edges) (C : ℝ) : Prop :=
  ∃ w : ℕ → ℕ → Vec,
    (∀ i < n, ∀ j < n, ∀ x : Vec,
      ∑ e ∈ range G.t, w i j e * (x (G.src e) - x (G.dst e)) = x i - x j) ∧
    (∀ i < n, ∀ j < n, ∑ e ∈ range G.t, |w i j e| ≤ (n : ℝ) - 1) ∧
    (∀ e < G.t, ∑ i ∈ range n, ∑ j ∈ range n, |w i j e| ≤ 2 * C)

def pathEnergy (n : ℕ) (x : Vec) : ℝ :=
  ∑ i ∈ range (n - 1), (x i - x (i + 1)) ^ 2

def clique (s : Finset ℕ) (x : Vec) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2) / 2

/-- The bridge joins vertices zero and a. -/
def bridgeEnergy (a b : ℕ) (x : Vec) : ℝ :=
  clique (range a) x + clique (Ico a (a + b)) x + (x 0 - x a) ^ 2

end BisectionBounds
-- END SHARED DEFINITIONS
