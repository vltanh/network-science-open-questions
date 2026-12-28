module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CutFactors

variable {I J : Type}

def pair (x : ℕ) : ℕ := x * (x - 1)

def layer (x t : ℕ) : ℕ := if t + 2 ≤ x then x else 0

def mass [Fintype I] (p : I → ℕ) (t : ℕ) : ℕ := ∑ i, layer (p i) t

def pairs [Fintype I] (p : I → ℕ) : ℕ := ∑ i, pair (p i)

def row [Fintype J] (M : I → J → ℕ) (i : I) : ℕ := ∑ j, M i j

def col [Fintype I] (M : I → J → ℕ) (j : J) : ℕ := ∑ i, M i j

def score [Fintype I] [Fintype J] (M : I → J → ℕ) : ℕ := ∑ i, pairs (M i)

/-- Sum of common threshold masses. A cap at the total mass suffices. -/
def profile [Fintype I] [Fintype J] (N : ℕ) (p : I → ℕ) (q : J → ℕ) : ℕ :=
  ∑ t ∈ range N, min (mass p t) (mass q t)

def factors (T U P Q : ℕ) : Prop :=
  let D := Real.sqrt ((P : ℝ) * Q)
  0 < (U : ℝ) / D ∧ (U : ℝ) / D ≤ 1 ∧
  0 ≤ (T : ℝ) / U ∧ (T : ℝ) / U ≤ 1 ∧
  (T : ℝ) / D = ((U : ℝ) / D) * ((T : ℝ) / U)

def cut (p : I → ℕ) (i : I) (a : ℕ) (x : I) : ℕ :=
  if x = i then p i - a else p x

def put (M : I → J → ℕ) (i : I) (j : J) (a : ℕ) (x : I) (y : J) : ℕ :=
  M x y + if x = i then (if y = j then a else 0) else 0

/-- Repeatedly match a largest residual row and column, allowing arbitrary ties. -/
inductive Greedy : (I → ℕ) → (J → ℕ) → (I → J → ℕ) → Prop where
  | empty : Greedy (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
  | step {p : I → ℕ} {q : J → ℕ} {M : I → J → ℕ} (i : I) (j : J)
      (hi : ∀ x, p x ≤ p i) (hj : ∀ y, q y ≤ q j)
      (pos : 0 < min (p i) (q j))
      (rest : Greedy (cut p i (min (p i) (q j))) (cut q j (min (p i) (q j))) M) :
      Greedy p q (put M i j (min (p i) (q j)))

/-- Reserve one group of four or five for a nonzero remainder. -/
def bonus (x : ℕ) : ℤ :=
  ↑(x / 3 - if x % 3 = 0 then 0 else 1)

/-- The threshold is t + 2. Weights use three times the scale of ordered pairs. -/
def weight (t x : ℕ) : ℤ :=
  3 * layer x t - (if t = 0 then (if x = 3 then 1 else 0) else 0) +
    (if t = 1 then bonus x else 0) -
    (if t = 2 then (if x = 6 then 2 else 0) else 0) -
    (if t = x - 2 then (if 7 ≤ x then bonus x else 0) else 0)

def height (a x : ℕ) : ℤ := ∑ t ∈ range (a - 1), weight t x

def loading [Fintype I] (p : I → ℕ) (t : ℕ) : ℤ := ∑ i, weight t (p i)

def envelope [Fintype I] [Fintype J] (N : ℕ) (p : I → ℕ) (q : J → ℕ) : ℤ :=
  ∑ t ∈ range N, min (loading p t) (loading q t)

end CutFactors
-- END SHARED DEFINITIONS

open CutFactors
open scoped Classical

namespace CutFactorsChallenge

theorem profile_bound {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N) :
    score M ≤ profile N (row M) (col M) ∧
    profile N (row M) (col M) ≤ min (pairs (row M)) (pairs (col M)) := by sorry

theorem split_score {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N)
    (hp : 0 < pairs (row M)) (hq : 0 < pairs (col M)) :
    factors (score M) (profile N (row M) (col M)) (pairs (row M)) (pairs (col M)) := by sorry

theorem profile_step {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) (p : I → ℕ) (q : J → ℕ) (i : I) (j : J)
    (hi : ∀ x, p x ≤ p i) (hij : p i ≤ q j) :
    2 * profile N p q ≤ 3 * pair (p i) +
      2 * profile N (cut p i (p i)) (cut q j (p i)) := by sorry

theorem greedy_exists {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℕ) (q : J → ℕ) (ht : ∑ i, p i = ∑ j, q j) :
    ∃ M, Greedy p q M := by sorry

theorem greedy_bound {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) {p : I → ℕ} {q : J → ℕ} {M : I → J → ℕ} (h : Greedy p q M) :
    row M = p ∧ col M = q ∧ 2 * profile N p q ≤ 3 * score M := by sorry

theorem sharp :
    ∃ (M : Fin 2 → Fin 2 → ℕ), Greedy ![2,2] ![3,1] M ∧
      score M = 2 ∧ profile 4 ![2,2] ![3,1] = 3 ∧
      ∀ A : Fin 2 → Fin 2 → ℕ, row A = ![2,2] → col A = ![3,1] → score A ≤ 2 := by sorry

theorem weight_add (t x y : ℕ) :
    0 ≤ weight t x ∧ weight t x + weight t y ≤ weight t (x + y) := by sorry

theorem weight_total (x N : ℕ) (h : x - 1 ≤ N) :
    ∑ t ∈ range N, weight t x = 3 * (pair x : ℤ) := by sorry

theorem envelope_bound {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N) :
    3 * (score M : ℤ) ≤ envelope N (row M) (col M) := by sorry

theorem height_loss (a d : ℕ) :
    height a (a+d) - height a d ≤ 4 * (pair a : ℤ) := by sorry

theorem greedy_envelope {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) {p : I → ℕ} {q : J → ℕ} {M : I → J → ℕ} (h : Greedy p q M)
    (hp : ∀ i, p i ≤ N) : envelope N p q ≤ 4 * (score M : ℤ) := by sorry

theorem envelope_sharp :
    envelope 4 ![2,2] ![3,1] = 8 ∧
      ∀ A : Fin 2 → Fin 2 → ℕ, row A = ![2,2] → col A = ![3,1] → score A ≤ 2 := by sorry

end CutFactorsChallenge
