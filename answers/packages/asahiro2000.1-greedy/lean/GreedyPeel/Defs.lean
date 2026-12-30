module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace GreedyPeel

def degree {V : Type} (E : V → V → ℝ) (S : Finset V) (x : V) : ℝ :=
  ∑ y ∈ S, E x y

def volume {V : Type} (E : V → V → ℝ) (S W : Finset V) : ℝ :=
  ∑ x ∈ W, degree E S x

def phase (x q j : ℝ) : ℝ := (2*j*x-q)/(j*(j-1))

def maximal (k : ℝ) (q : ℕ → ℝ) (j : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ t ≤ N, (j t : ℝ) ≤ k+t) ∧ 2 ≤ k ∧ (∀ t ≤ N, (j t : ℝ)*(k+t-1) ≤ q t ∧
    q t < ((j t : ℝ)+1)*(k+t-1)) ∧
    ∀ t < N, q (t+1) = q t + 2*j t

def legal (k : ℝ) (q : ℕ → ℝ) (d : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ t < N, (d t : ℝ)*(k+t-1) ≤ q t ∧ q (t+1) = q t + 2*d t

def charge (w C d p : ℕ → ℝ) (N : ℕ) : Prop :=
  1 < w 0 ∧ 0 ≤ C 0 ∧ ∀ t < N,
    0 ≤ p t ∧ d t * (w t-1) ≤ C t ∧
    ((w (t+1) = w t+1 ∧ C (t+1) ≤ C t + 2*d t) ∨
     (w (t+1) = w t ∧ C (t+1) ≤ C t + p t))

def gain (b g : ℝ) : ℝ := g*(b-g)

end GreedyPeel
-- END SHARED DEFINITIONS
