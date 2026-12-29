module

public import RandomMetric.Embedding

public section
open Finset
open RandomMetric
open scoped Classical

namespace RandomMetricChallenge

theorem obstruction {E I : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u v : I → E) (F : I → I → Prop)
    (h : ∀ i, ‖u i - v i‖ = 2)
    (hF : ∀ i j, F i j → ‖u i - u j‖ ≤ 1 ∧ ‖u j - v i‖ ≤ 1) :
    Fits F (Module.finrank ℝ E + 1) := by
  exact RandomMetric.obstruction u v F h hF

theorem peaks {V C J : Type} [Fintype J] [Nonempty J]
    (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) (h : Code G c s)
    (u x : V) :
    (x = u → peak c s u (feature c s x) = 1) ∧
    (c x ≠ c u → peak c s u (feature c s x) = 0) ∧
    (x ≠ u → -(1/2) ≤ peak c s u (feature c s x) ∧ peak c s u (feature c s x) ≤ 0) := by
  exact RandomMetric.peaks G c s h u x

theorem distances {V C J : Type} [Fintype V] [Fintype C] [Fintype J] [Nonempty J]
    (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) (h : Code G c s) (x y : V) :
    ‖test G c s (feature c s x) - test G c s (feature c s y)‖ = gap G x y := by
  exact RandomMetric.distances G c s h x y

theorem realization {V C J : Type} [Fintype V] [Fintype C] [Fintype J] [Nonempty J]
    (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) (h : Code G c s) :
    ∃ U : Submodule ℝ (((C × J) ⊕ (V × V)) → ℝ),
      Module.finrank ℝ U ≤ Fintype.card C * (Fintype.card J + 1) ∧
      ∃ f : V → U, ∀ x y, ‖f x - f y‖ = gap G x y := by
  exact RandomMetric.realization G c s h

end RandomMetricChallenge
