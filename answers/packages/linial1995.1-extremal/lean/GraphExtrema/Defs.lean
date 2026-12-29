module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace GraphExtrema

variable {V : Type} [MetricSpace V]

def profile (a b c : V) (r : ℝ) (z : V) : Prop :=
  dist a z + dist b c ≤ dist c z + dist a b ∧
  dist b z + dist a c ≤ dist c z + dist a b ∧
  dist c z - dist b z = r

def first (a b c : V) (x : V) : ℝ :=
  max (-dist a x) (dist b c - dist a b - dist c x)

def second (b c : V) (r : ℝ) (x : V) : ℝ :=
  max (-dist c x) (-r - dist b x)

def tight (f : V → ℝ) (x y : V) : Prop := |f x - f y| = dist x y

def short (f : V → ℝ) : Prop := ∀ x y, |f x - f y| ≤ dist x y

def realizes (S : Finset V) (W : Finset (V → ℝ)) : Prop :=
  (∀ f ∈ W, short f) ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ f ∈ W, tight f x y

def threshold (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 3 + 3 * m * threshold m k

end GraphExtrema
-- END SHARED DEFINITIONS
