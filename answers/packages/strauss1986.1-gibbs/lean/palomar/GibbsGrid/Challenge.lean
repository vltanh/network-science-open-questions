module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace GibbsGrid

def weight (x y : ℝ) := Real.exp (-max x y)

def diff (x : ℝ) (j : ℕ) := weight x j - weight x (j+1 : ℕ)

def step (x : ℝ) (j : ℕ) :=
  (Set.Iio ((j+1 : ℕ) : ℝ)).indicator (fun _ => diff x j)

def kernel (x : ℝ) (J : ℕ) (y : ℝ) :=
  weight x J + ∑ j ∈ range J, step x j y

def vol (μ : Measure ℝ) (t : ℝ) := μ.real (Set.Iio t)

def grid (μ : Measure ℝ) (x : ℝ) (J : ℕ) :=
  weight x J + ∑ j ∈ range J, vol μ (j+1 : ℕ) * diff x j

def Z (μ : Measure ℝ) := ∫ y, weight 0 y ∂μ

def outside (x : ℝ) := (Set.Ici x).indicator (weight 0)

def tail (μ : Measure ℝ) (x : ℝ) := ∫ y, outside x y ∂μ

def prob (μ : Measure ℝ) (x : ℝ) := tail μ x / Z μ

def ratio (μ : Measure ℝ) (x : ℝ) (J : ℕ) :=
  grid μ x J / grid μ 0 J

def cutoff (μ : Measure ℝ) (m : ℝ) :=
  ⌈m - Real.log (vol μ (m/4))⌉₊

def test (μ : Measure ℝ) (m x : ℝ) :=
  if 0 < vol μ (m/4) then ratio μ x (cutoff μ m) else 1

def concentrates (f : ℕ → ℝ → ℝ) (m : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n => f n (ε*m n)) atTop (𝓝 0)

end GibbsGrid
-- END SHARED DEFINITIONS

open GibbsGrid
open scoped Classical

namespace GibbsGridChallenge

theorem telescope (x y : ℝ) (J : ℕ) :
    kernel x J y = weight x (min ⌊y⌋₊ J : ℕ) := by sorry

theorem bounds (x y : ℝ) (J : ℕ) (hx : 0 ≤ x) :
    outside x y ≤ kernel x J y ∧
    kernel x J y ≤ Real.exp 1 * outside (x/2) y +
      Real.exp (-(x/2)) * weight 0 y + Real.exp (-(J : ℝ)) := by sorry

theorem average (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (J : ℕ) :
    (∫ y, kernel x J y ∂μ) = grid μ x J := by sorry

theorem comparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (J : ℕ)
    (hx : 0 ≤ x) :
    tail μ x ≤ grid μ x J ∧
    grid μ x J ≤ Real.exp 1 * tail μ (x/2) +
      Real.exp (-(x/2)) * Z μ + Real.exp (-(J : ℝ)) := by sorry

theorem baseline (μ : Measure ℝ) [IsProbabilityMeasure μ] (J : ℕ) :
    Z μ ≤ grid μ 0 J ∧
    grid μ 0 J ≤ Real.exp 1 * Z μ + Real.exp (-(J : ℝ)) := by sorry

theorem stopping (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (hm : 0 ≤ m) (hv : 0 < vol μ (m/4)) :
    Real.exp (-(cutoff μ m : ℝ)) ≤ Real.exp (-(3*m/4)) * Z μ := by sorry

theorem normalized (μ : Measure ℝ) [IsProbabilityMeasure μ] (x m : ℝ) (J : ℕ)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hz : 0 < Z μ)
    (hc : Real.exp (-(J : ℝ)) ≤ Real.exp (-(3*m/4)) * Z μ) :
    prob μ x ≤ (Real.exp 1 + 1) * ratio μ x J ∧
    ratio μ x J ≤ Real.exp 1 * prob μ (x/2) +
      Real.exp (-(x/2)) + Real.exp (-(3*m/4)) := by sorry

theorem measured (μ : Measure ℝ) [IsProbabilityMeasure μ] (x m : ℝ)
    (hx : 0 ≤ x) (hxm : x ≤ m) (hz : 0 < Z μ) :
    prob μ x ≤ (Real.exp 1 + 1) * test μ m x ∧
    test μ m x ≤ Real.exp 1 * prob μ (x/4) +
      Real.exp (-(x/2)) + Real.exp (-(3*m/4)) := by sorry

theorem criterion (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (m : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hz : ∀ n, 0 < Z (μ n)) :
    concentrates (fun n => prob (μ n)) m ↔
      concentrates (fun n => test (μ n) (m n)) m := by sorry

theorem doubleCount (N j : ℕ) (hj : 3*(j+1) ≤ N) :
    2 * N.choose j ≤ N.choose (j+1) := by sorry

theorem preserve (a b t : ℝ) (hab : a ≤ b) (ht : ¬ (a < t ∧ t ≤ b)) :
    a < t ↔ b < t := by sorry

theorem shift (A B c : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < c) :
    B * Real.exp (-(Real.log A + Real.log c)) =
      (B/A) * (1/c) := by sorry

theorem amplification {V : Type} [Fintype V] (s : Finset V) (p : V → ℝ)
    (a : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∀ i ∈ s, a ≤ p i) :
    (s.card : ℝ) * a ≤ ∑ i, p i := by sorry

theorem growth (N i j : ℕ) (hij : i ≤ j) (hj : 3*j ≤ N) :
    2^(j-i) * N.choose i ≤ N.choose j := by sorry

theorem volumeCode (Q : Finset ℝ) (a b : ℝ)
    (h : (Q.filter (· ≤ a)).card = (Q.filter (· ≤ b)).card) :
    ∀ t ∈ Q, a < t ↔ b < t := by sorry

theorem offsets (B : Finset ℕ) (q r : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ j ∈ B, f j ≤ q) (hg : ∀ j ∈ B, g (f j) ≤ j) :
    B.card ≤ (q+1)*r + (B.filter (fun j => r ≤ j-g (f j))).card := by sorry

theorem obstruction (N : ℕ) (B : Finset ℕ) (Q : Finset ℝ) (c : ℝ) (r : ℕ)
    (hb : ∀ j ∈ B, 3*j ≤ N) (hc : 0 < c) :
    let d := fun j => Real.log (N.choose j) + Real.log c
    ∃ d' : ℕ → ℝ, (∀ j ∈ B, d' j ∈ B.image d ∧ ∀ t ∈ Q, d j < t ↔ d' j < t) ∧
      ((B.card - (Q.card+1)*r : ℕ) : ℝ) * ((2:ℝ)^r * (1/c)) ≤
        ∑ j ∈ B, (N.choose j : ℝ) * Real.exp (-d' j) := by sorry

end GibbsGridChallenge
