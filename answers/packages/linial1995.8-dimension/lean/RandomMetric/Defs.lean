module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RandomMetric

variable {I V C J : Type}

/-- A real matrix with prescribed zeros and a bound on the column rank. -/
def Fits (F : I → I → Prop) (r : ℕ) : Prop :=
  ∃ M : I → I → ℝ, (∀ i, M i i = 1) ∧ (∀ i j, F i j → M i j = 0) ∧
    ∃ U : Submodule ℝ (I → ℝ), Module.finrank ℝ U ≤ r ∧ ∀ j, (fun i => M i j) ∈ U

def gap (G : V → V → Prop) (x y : V) : ℝ :=
  if x = y then 0 else if G x y then 1 else 2

structure Code [Fintype J] (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) : Prop where
  symm : ∀ x y, G x y → G y x
  proper : ∀ x y, G x y → c x ≠ c y
  sign : ∀ x j, s x j = 1 ∨ s x j = -1
  corr : ∀ x y, x ≠ y → c x = c y → 5 * |∑ j, s x j * s y j| ≤ Fintype.card J

def feature (c : V → C) (s : V → J → ℝ) (x : V) (k : C) (j : Option J) : ℝ :=
  if c x = k then j.elim 1 (s x) else 0

def peak [Fintype J] (c : V → C) (s : V → J → ℝ) (u : V)
    (z : C → Option J → ℝ) : ℝ :=
  (5 * (∑ j, s u j * z (c u) (some j)) / Fintype.card J - z (c u) none) / 4

def test [Fintype J] (G : V → V → Prop) (c : V → C) (s : V → J → ℝ)
    (z : C → Option J → ℝ) : (C × J) ⊕ (V × V) → ℝ
  | .inl (k, j) => z k (some j)
  | .inr (u, v) => if c u = c v ∨ G u v then 0 else peak c s u z - peak c s v z

end RandomMetric
-- END SHARED DEFINITIONS
