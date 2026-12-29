module

public import GraphExtrema.Blocks

public section
open Finset
open GraphExtrema
open scoped Classical

namespace GraphExtremaChallenge

theorem selectProfile {X : Type} [MetricSpace X] (a b c : X) (U : Finset X)
    (R : Finset ℝ) (hR : ∀ x y z : X, dist x z - dist y z ∈ R)
    (m : ℕ) (hm : 3 * R.card * m ≤ U.card) :
    ∃ T ⊆ U, m ≤ T.card ∧ ∃ r ∈ R,
      (∀ z ∈ T, profile a b c r z) ∨ (∀ z ∈ T, profile b c a r z) ∨
      (∀ z ∈ T, profile c a b r z) := by
  exact GraphExtrema.selectProfile a b c U R hR m hm

theorem coverTriple {X : Type} [MetricSpace X] (a b c : X) (T : Finset X)
    (ht : T.Nonempty) (r : ℝ) (hp : ∀ z ∈ T, profile a b c r z)
    (W : Finset (X → ℝ)) (hw : realizes T W) :
    realizes (insert a (insert b (insert c T))) (insert (first a b c) (insert (second b c r) W)) := by
  exact GraphExtrema.coverTriple a b c T ht r hp W hw

theorem compress {X : Type} [MetricSpace X] (S : Finset X)
    (R : Finset ℝ) (hR : ∀ x y z : X, dist x z - dist y z ∈ R)
    (k : ℕ) (hs : threshold R.card k ≤ S.card) :
    ∃ W, realizes S W ∧ W.card + k + 1 ≤ S.card := by
  exact GraphExtrema.compress S R hR k hs

theorem separate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (h : ‖a - b‖ = 2) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ f (a - b) = 2 ∧
      ∀ x, ‖a - x‖ ≤ 1 → ‖x - b‖ ≤ 1 → f x = f a - 1 := by
  exact GraphExtrema.separate a b h

theorem blocks {E I : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] (F : I → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] (P : ∀ i, E →ₗ[ℝ] F i) (U : I → Submodule ℝ E)
    (h : ∀ i j, i ≠ j → ∀ x ∈ U i, P j x = 0) :
    (∑ i, Module.finrank ℝ ((U i).map (P i))) + Module.finrank ℝ (LinearMap.pi P).ker ≤
      Module.finrank ℝ E := by
  exact GraphExtrema.blocks F P U h

end GraphExtremaChallenge
