module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The excess threshold in a multigraph waiting game

The clean history coefficients define an independent random threshold
with a mass at infinity. The finite law and mean identities require
the clean coefficient formula for the tail of the game. The asymptotic
conclusion takes explicit hypotheses on the clean and capped means.
-/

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

open ExcessClock
open scoped Classical

namespace ExcessClockChallenge

theorem ratios :
    ratio 0 = 1 ∧ ratio 1 = 1 ∧
    ∀ j : ℕ, ratio (j+2) =
      ratio (j+1) * ((j+1 : ℝ)*(j+2 : ℝ)) / ((j+1 : ℝ)*(j+2 : ℝ)+5/36) := by sorry

theorem massLimit : Tendsto ratio atTop (𝓝 q) := by sorry

theorem thresholds :
    (∀ j : ℕ, 0 ≤ atom j ∧ atom j ≤ 5 / (36*(j+1 : ℝ)*(j+2 : ℝ))) ∧
    (∀ r : ℕ, HasSum (fun j : ℕ => if r < j+2 then atom j else 0) (ratio r - q)) := by sorry

theorem splitLaw {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C T : Ω → ℕ)
    (R M : Ω → ℕ → ℕ) (m : ℕ)
    (hr : ∀ a j, m < C a → (m < M a j ↔ R a m < j+2))
    (ht : tail w T m = filtered w C R m) :
    HasSum (fun j => atom j * tail w (capped C M j) m)
      (tail w T m - q * tail w C m) := by sorry

theorem splitMean {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C T : Ω → ℕ)
    (R M : Ω → ℕ → ℕ)
    (hr : ∀ m a j, m < C a → (m < M a j ↔ R a m < j+2))
    (ht : ∀ m, tail w T m = filtered w C R m) :
    HasSum (fun j => atom j * expected w (capped C M j))
      (expected w T - q * expected w C) := by sorry

theorem meanStep (r : ℕ) (hr : 0 < r) :
    u (r+1) = u r * (r-1/3 : ℝ) * (r+1/6 : ℝ) / ((r-1/2 : ℝ) * r) := by sorry

theorem term (j : ℕ) : atom j * u (j+2) / 2 = (5 * u 2 / 154) * coeff j := by sorry

theorem majorant :
    Summable (fun j : ℕ => atom j * (j+2 : ℝ)^(1/3 : ℝ)) := by sorry

theorem coefficientSum :
    Summable coeff ∧ HasSum (fun j => atom j * u (j+2) / 2) correction := by sorry

theorem transfer (T C : ℕ → ℝ) (H : ℕ → ℕ → ℝ) (c : ℝ)
    (hm : ∀ n, HasSum (fun j => atom j * H n j) (T n - q * C n))
    (hc : Tendsto (fun n => scaled n (C n - c * late n)) atTop (𝓝 0))
    (hh : ∀ j, Tendsto (fun n => scaled n (H n j)) atTop (𝓝 (u (j+2))))
    (hb : ∃ A : ℝ, ∀ n j, |scaled n (H n j)| ≤ A * (j+2 : ℝ)^(1/3 : ℝ)) :
    Tendsto (fun n => (T n - (n : ℝ)/2 - q * c * late n) / (n : ℝ)^(2/3 : ℝ))
      atTop (𝓝 correction) := by sorry

theorem duration {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] (w : ∀ n, Ω n → ℝ)
    (C T : ∀ n, Ω n → ℕ) (R M : ∀ n, Ω n → ℕ → ℕ) (c : ℝ)
    (hr : ∀ n m a j, m < C n a → (m < M n a j ↔ R n a m < j+2))
    (ht : ∀ n m, tail (w n) (T n) m = filtered (w n) (C n) (R n) m)
    (hc : Tendsto (fun n => scaled n (expected (w n) (C n) - c * late n)) atTop (𝓝 0))
    (hh : ∀ j, Tendsto
      (fun n => scaled n (expected (w n) (capped (C n) (M n) j))) atTop (𝓝 (u (j+2))))
    (hb : ∃ A : ℝ, ∀ n j, |scaled n (expected (w n) (capped (C n) (M n) j))| ≤
      A * (j+2 : ℝ)^(1/3 : ℝ)) :
    Tendsto (fun n => (expected (w n) (T n) - (n : ℝ)/2 - q * c * late n) / (n : ℝ)^(2/3 : ℝ))
      atTop (𝓝 correction) := by sorry

end ExcessClockChallenge
