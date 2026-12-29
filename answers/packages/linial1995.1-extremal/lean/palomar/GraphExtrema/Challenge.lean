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

open GraphExtrema
open scoped Classical

namespace GraphExtremaChallenge

theorem selectProfile {X : Type} [MetricSpace X] (a b c : X) (U : Finset X)
    (R : Finset ℝ) (hR : ∀ x y z : X, dist x z - dist y z ∈ R)
    (m : ℕ) (hm : 3 * R.card * m ≤ U.card) :
    ∃ T ⊆ U, m ≤ T.card ∧ ∃ r ∈ R,
      (∀ z ∈ T, profile a b c r z) ∨ (∀ z ∈ T, profile b c a r z) ∨
      (∀ z ∈ T, profile c a b r z) := by sorry

theorem coverTriple {X : Type} [MetricSpace X] (a b c : X) (T : Finset X)
    (ht : T.Nonempty) (r : ℝ) (hp : ∀ z ∈ T, profile a b c r z)
    (W : Finset (X → ℝ)) (hw : realizes T W) :
    realizes (insert a (insert b (insert c T))) (insert (first a b c) (insert (second b c r) W)) := by sorry

theorem compress {X : Type} [MetricSpace X] (S : Finset X)
    (R : Finset ℝ) (hR : ∀ x y z : X, dist x z - dist y z ∈ R)
    (k : ℕ) (hs : threshold R.card k ≤ S.card) :
    ∃ W, realizes S W ∧ W.card + k + 1 ≤ S.card := by sorry

theorem separate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (h : ‖a - b‖ = 2) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f (a - b) = 2 ∧
      ∀ x, ‖a - x‖ ≤ 1 → ‖x - b‖ ≤ 1 → f x = f a - 1 := by sorry

theorem blocks {E I : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] (F : I → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] (P : ∀ i, E →ₗ[ℝ] F i) (U : I → Submodule ℝ E)
    (h : ∀ i j, i ≠ j → ∀ x ∈ U i, P j x = 0) :
    (∑ i, Module.finrank ℝ ((U i).map (P i))) + Module.finrank ℝ (LinearMap.pi P).ker ≤
      Module.finrank ℝ E := by sorry

end GraphExtremaChallenge
