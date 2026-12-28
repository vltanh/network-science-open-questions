module

public import GibbsGrid.Graph

public section
open Finset MeasureTheory Filter Topology
open GibbsGrid
open scoped Classical

namespace GibbsGridChallenge

theorem telescope (x y : ℝ) (J : ℕ) :
    kernel x J y = weight x (min ⌊y⌋₊ J : ℕ) := by
  exact GibbsGrid.telescope x y J

theorem bounds (x y : ℝ) (J : ℕ) (hx : 0 ≤ x) :
    outside x y ≤ kernel x J y ∧
    kernel x J y ≤ Real.exp 1 * outside (x/2) y +
      Real.exp (-(x/2)) * weight 0 y + Real.exp (-(J : ℝ)) := by
  exact GibbsGrid.bounds x y J hx

theorem average (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (J : ℕ) :
    (∫ y, kernel x J y ∂μ) = grid μ x J := by
  exact GibbsGrid.average μ x J

theorem comparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (J : ℕ)
    (hx : 0 ≤ x) :
    tail μ x ≤ grid μ x J ∧
    grid μ x J ≤ Real.exp 1 * tail μ (x/2) +
      Real.exp (-(x/2)) * Z μ + Real.exp (-(J : ℝ)) := by
  exact GibbsGrid.comparison μ x J hx

theorem baseline (μ : Measure ℝ) [IsProbabilityMeasure μ] (J : ℕ) :
    Z μ ≤ grid μ 0 J ∧
    grid μ 0 J ≤ Real.exp 1 * Z μ + Real.exp (-(J : ℝ)) := by
  exact GibbsGrid.baseline μ J

theorem stopping (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (hm : 0 ≤ m) (hv : 0 < vol μ (m/4)) :
    Real.exp (-(cutoff μ m : ℝ)) ≤ Real.exp (-(3*m/4)) * Z μ := by
  exact GibbsGrid.stopping μ m hm hv

theorem normalized (μ : Measure ℝ) [IsProbabilityMeasure μ] (x m : ℝ) (J : ℕ)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hz : 0 < Z μ)
    (hc : Real.exp (-(J : ℝ)) ≤ Real.exp (-(3*m/4)) * Z μ) :
    prob μ x ≤ (Real.exp 1 + 1) * ratio μ x J ∧
    ratio μ x J ≤ Real.exp 1 * prob μ (x/2) +
      Real.exp (-(x/2)) + Real.exp (-(3*m/4)) := by
  exact GibbsGrid.normalized μ x m J hx hm hz hc

theorem measured (μ : Measure ℝ) [IsProbabilityMeasure μ] (x m : ℝ)
    (hx : 0 ≤ x) (hxm : x ≤ m) (hz : 0 < Z μ) :
    prob μ x ≤ (Real.exp 1 + 1) * test μ m x ∧
    test μ m x ≤ Real.exp 1 * prob μ (x/4) +
      Real.exp (-(x/2)) + Real.exp (-(3*m/4)) := by
  exact GibbsGrid.measured μ x m hx hxm hz

theorem criterion (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (m : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hz : ∀ n, 0 < Z (μ n)) :
    concentrates (fun n => prob (μ n)) m ↔
      concentrates (fun n => test (μ n) (m n)) m := by
  exact GibbsGrid.criterion μ m hm hz

theorem doubleCount (N j : ℕ) (hj : 3*(j+1) ≤ N) :
    2 * N.choose j ≤ N.choose (j+1) := by
  exact GibbsGrid.doubleCount N j hj

theorem preserve (a b t : ℝ) (hab : a ≤ b) (ht : ¬ (a < t ∧ t ≤ b)) :
    a < t ↔ b < t := by
  exact GibbsGrid.preserve a b t hab ht

theorem shift (A B c : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < c) :
    B * Real.exp (-(Real.log A + Real.log c)) =
      (B/A) * (1/c) := by
  exact GibbsGrid.shift A B c ha hb hc

theorem amplification {V : Type} [Fintype V] (s : Finset V) (p : V → ℝ)
    (a : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∀ i ∈ s, a ≤ p i) :
    (s.card : ℝ) * a ≤ ∑ i, p i := by
  exact GibbsGrid.amplification s p a hp hs

theorem growth (N i j : ℕ) (hij : i ≤ j) (hj : 3*j ≤ N) :
    2^(j-i) * N.choose i ≤ N.choose j := by
  exact GibbsGrid.growth N i j hij hj

theorem volumeCode (Q : Finset ℝ) (a b : ℝ)
    (h : (Q.filter (· ≤ a)).card = (Q.filter (· ≤ b)).card) :
    ∀ t ∈ Q, a < t ↔ b < t := by
  exact GibbsGrid.volumeCode Q a b h

theorem offsets (B : Finset ℕ) (q r : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ j ∈ B, f j ≤ q) (hg : ∀ j ∈ B, g (f j) ≤ j) :
    B.card ≤ (q+1)*r + (B.filter (fun j => r ≤ j-g (f j))).card := by
  exact GibbsGrid.offsets B q r f g hf hg

theorem obstruction (N : ℕ) (B : Finset ℕ) (Q : Finset ℝ) (c : ℝ) (r : ℕ)
    (hb : ∀ j ∈ B, 3*j ≤ N) (hc : 0 < c) :
    let d := fun j => Real.log (N.choose j) + Real.log c
    ∃ d' : ℕ → ℝ, (∀ j ∈ B, d' j ∈ B.image d ∧ ∀ t ∈ Q, d j < t ↔ d' j < t) ∧
      ((B.card - (Q.card+1)*r : ℕ) : ℝ) * ((2:ℝ)^r * (1/c)) ≤
        ∑ j ∈ B, (N.choose j : ℝ) * Real.exp (-d' j) := by
  exact GibbsGrid.obstruction N B Q c r hb hc

end GibbsGridChallenge
