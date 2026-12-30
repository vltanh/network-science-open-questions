module

public import Quilt.Scales

public section
open Finset
open Quilt
open scoped Classical

namespace QuiltChallenge

theorem signBalance {I : Type} [Fintype I] (x y : I → ℝ) :
    ∃ s : I → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∑ i, s i * x i)^2 + (∑ i, s i * y i)^2 ≤ ∑ i, (x i^2 + y i^2) := by
  exact Quilt.signBalance x y

theorem splitWeights {I : Type} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ 32*x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ 32*y i ≤ 1)
    (sx : ∑ i, x i ≤ 1) (sy : ∑ i, y i ≤ 1) :
    ∃ s : I → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ e : ℝ, e = 1 ∨ e = -1 →
        (∑ i, (1+e*s i)*x i/2) ≤ 5/8 ∧ (∑ i, (1+e*s i)*y i/2) ≤ 5/8) := by
  exact Quilt.splitWeights x y hx hy sx sy

theorem portBound (f : Fork) :
    100 * (charge f.b + charge f.c) ≤ 97 * charge f.a + 10 * (f.t + f.z) := by
  exact Quilt.portBound f

theorem areaBound (f : Fork) :
    area f.b + area f.c + 3/100 * debit f ≤ area f.a ∧
    area f.b ≤ 98/100 * area f.a ∧ area f.c ≤ 98/100 * area f.a := by
  exact Quilt.areaBound f

theorem stripBound (f : Fork) :
    width f * (2*f.a.g + f.a.p) ≤ 20 * debit f ∧
    area f.a ≤ (2*f.a.g + f.a.p)^2 := by
  exact Quilt.stripBound f

theorem allocation (f : Fork) :
    ∃ δ u : ℝ, 0 ≤ δ ∧ δ < 1 ∧ 1/100 ≤ u ∧ u ≤ 99/100 ∧
      width f ≤ 20000 * δ * (2*f.a.g + f.a.p) ∧
      area f.b ≤ u * ((1-δ)^2 * area f.a) ∧
      area f.c ≤ (1-u) * ((1-δ)^2 * area f.a) := by
  exact Quilt.allocation f

theorem dissect {a : Cell} (t : Plan a) (x y : ℝ)
    (h : room a x y) : fits t x y := by
  exact Quilt.dissect t x y h

theorem weightedLevels (h : ℕ) :
    ∑ i ∈ range (h+1), (3/4:ℝ)^i * ((i:ℝ)+1) ≤ 16 := by
  exact Quilt.weightedLevels h

theorem tailLower (h : ℕ) (w : ℕ → ℝ) (A W : ℝ)
    (ha : 0 < A)
    (ht : ∀ i ≤ h, w i + A * ((h:ℝ)-i)^2 ≤ W)
    (hw : 33 * A * ((h:ℝ)+1) ≤ ∑ i ∈ range (h+1), (3/4:ℝ)^i * w i) :
    A * ((h:ℝ)+1)^2 ≤ W := by
  exact Quilt.tailLower h w A W ha ht hw

end QuiltChallenge
