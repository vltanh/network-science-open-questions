module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace EvenFactors

/-- Multiplier upon inserting a unit of even size into a pairing with j units. -/
def insertion (u : ℝ) (j : ℕ) : ℝ := (2*(j:ℝ)+u)/(2*j+1)

/-- Normalizing polynomial of the tilted single-vertex overlap with q = d − 2. -/
def partition (q z : ℝ) : ℝ := q*(q-1)/2 + 2*q*z + z^2

def mean (q z : ℝ) : ℝ := (2*q*z+2*z^2) / partition q z

def variance (q z : ℝ) : ℝ :=
  (2*q*z+4*z^2) / partition q z - mean q z ^ 2

def curvature (q x : ℝ) : ℝ :=
  (1/x + 2/(2-x) + 1/(q-2+x))/2

/-- Mutual contiguity of event weights on a sequence of spaces. -/
def contiguous {Ω : ℕ → Type} (P Q : ∀ n, Set (Ω n) → ℝ) : Prop :=
  ∀ A : ∀ n, Set (Ω n),
    Filter.Tendsto (fun n => P n (A n)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => Q n (A n)) Filter.atTop (nhds 0)

/-- Conditioning on S followed by projection under f. -/
def restricted {Ω Γ : ℕ → Type} (P : ∀ n, Set (Ω n) → ℝ)
    (S : ∀ n, Set (Ω n)) (f : ∀ n, Ω n → Γ n) (n : ℕ) (A : Set (Γ n)) : ℝ :=
  P n (S n ∩ f n ⁻¹' A) / P n (S n)

end EvenFactors
-- END SHARED DEFINITIONS
