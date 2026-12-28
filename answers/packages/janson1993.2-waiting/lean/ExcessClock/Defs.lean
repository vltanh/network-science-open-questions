module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Filter Function Real Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ExcessClock

/-- Clean kernel coefficients, normalized at excess zero. -/
def clean : ℕ → ℝ
  | 0 => 1
  | k+1 => clean k * (3/2) * (k+1/6 : ℝ) * (k+5/6 : ℝ) / (k+1 : ℝ)

/-- Coefficients of clean histories that stay on the top line. -/
def live : ℕ → ℝ
  | 0 => 1
  | 1 => 5/24
  | j+2 => live (j+1) * (3/2) * (j+1 : ℝ)

def ratio (k : ℕ) : ℝ := live k / clean k

def q : ℝ := 5 * π / 18

/-- Mass at the finite threshold j+2. -/
def atom (j : ℕ) : ℝ := ratio (j+1) - ratio (j+2)

def tail {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (T : Ω → ℕ) (m : ℕ) : ℝ :=
  ∑ a, w a * (if m < T a then 1 else 0)

def filtered {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C : Ω → ℕ)
    (R : Ω → ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ a, w a * (if m < C a then ratio (R a m) else 0)

def expected {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (T : Ω → ℕ) : ℝ :=
  ∑ a, w a * T a

def capped {Ω : Type} (C : Ω → ℕ) (M : Ω → ℕ → ℕ) (j : ℕ) (a : Ω) : ℕ :=
  min (C a) (M a j)

/-- Critical mean for positive excess r. -/
def u (r : ℕ) : ℝ :=
  (3/4 : ℝ)^(1/3 : ℝ) * Gamma (2*r - 2/3 : ℝ) / Gamma (2*r - 1 : ℝ)

/-- Coefficients of the generalized hypergeometric series at one. -/
def coeff : ℕ → ℝ
  | 0 => 1
  | j+1 => coeff j * (j+1 : ℝ) * (j+5/3 : ℝ) /
      ((j+3/2 : ℝ) * (j+17/6 : ℝ))

def correction : ℝ := (5 * u 2 / 154) * ∑' j, coeff j

def scaled (n : ℕ) (x : ℝ) : ℝ := (2*x-n)/(n : ℝ)^(2/3 : ℝ)

def late (n : ℕ) : ℝ := (n : ℝ)^(3/4 : ℝ)

end ExcessClock
-- END SHARED DEFINITIONS
