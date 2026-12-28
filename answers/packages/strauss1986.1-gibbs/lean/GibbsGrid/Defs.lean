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
