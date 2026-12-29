module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SpinLimits

def layer (s : Finset ℕ) (w y : ℕ → ℝ) :=
  ∑ i ∈ s, w i * y i

def overlap (t x y : ℝ) := max (min (t-x) (t-y) - max (-x) (-y)) 0

def mesh (b : ℝ) (n : ℕ) := (1/b)^(n+2)

def rightQ (F : ℝ → ℝ) (h : ℝ) := (F (1+h)-F 1)/h

def leftQ (F : ℝ → ℝ) (h : ℝ) := (F (1-h)-F 1)/(-h)

def Concentrated (F : ℝ → ℝ) :=
  ∃ b l A : ℝ, 1 < l ∧ l < b ∧ 0 < A ∧
    ∀ n : ℕ, A * mesh l n ≤ F (1+mesh b n) - F (1-mesh b n)

def Corner (F : ℝ → ℝ) :=
  ∃ b A : ℝ, 1 < b ∧ 0 < A ∧
    ∀ n : ℕ, A ≤ rightQ F (mesh b n) - leftQ F (mesh b n)

def Obstruction (V : ℝ → ℝ) :=
  Concentrated (deriv V) ∨ Corner (deriv (deriv V))

def Thin (M : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ t : ℝ, 0 < t → M t ≤ A*t+ε*t^2

end SpinLimits
-- END SHARED DEFINITIONS

open SpinLimits
open scoped Classical

namespace SpinLimitsChallenge

theorem refineCell (s : Finset ℕ) (mass spin : ℝ) (w a y : ℕ → ℝ)
    (hm : layer s w a = mass) :
    layer s w y - mass*spin = layer s w (fun i => y i - a i * spin) := by sorry

theorem orthogonal (s : Finset ℕ) (w v : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, K i j = if i = j then v i else 0) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j) = ∑ i ∈ s, (w i)^2 * v i := by sorry

theorem lengthKernel (t x y : ℝ) :
    overlap t x y = max (t - |x-y|) 0 := by sorry

theorem decayRate (b l : ℝ) (hb : 0 < b) (hl : b < l^2) :
    0 < b/l^2 ∧ b/l^2 < 1 := by sorry

theorem nonGaussian (M : ℝ → ℝ) (v : ℝ) (hv : 0 < v) (hm : Thin M) :
    ¬ ∀ t : ℝ, 0 < t → M t = v*t^2/2 := by sorry

theorem zoom (b : ℝ) (hb : 1 < b) :
    Tendsto (mesh b) atTop (𝓝[≠] (0:ℝ)) ∧
    Tendsto (fun n => -mesh b n) atTop (𝓝[≠] (0:ℝ)) := by sorry

theorem quotients (F : ℝ → ℝ) (b : ℝ) (hb : 1 < b) (hf : DifferentiableAt ℝ F 1) :
    Tendsto (fun n => rightQ F (mesh b n)) atTop (𝓝 (deriv F 1)) ∧
    Tendsto (fun n => leftQ F (mesh b n)) atTop (𝓝 (deriv F 1)) := by sorry

theorem cylinders (F : ℝ → ℝ) (h : Concentrated F) :
    ¬ DifferentiableAt ℝ F 1 := by sorry

theorem hinge (F : ℝ → ℝ) (A B C h : ℝ) (hh : 0 < h)
    (hf : ∀ t ∈ Set.Icc (1-h) (1+h), F t = A + B*t + C*max (1-t) 0) :
    rightQ F h - leftQ F h = C := by sorry

theorem kink (F : ℝ → ℝ) (h : Corner F) :
    ¬ DifferentiableAt ℝ F 1 := by sorry

theorem notPower (V : ℝ → ℝ) (p C : ℝ) (h : Obstruction V) :
    ¬ ∀ t : ℝ, 0 < t → V t = C*t^p := by sorry

theorem oscillation (V : ℝ → ℝ) (p : ℝ) (h : Obstruction V) :
    ∃ t : ℝ, 0 < t ∧ V t / t^p ≠ V 1 := by sorry

theorem divergent (V : ℝ → ℝ) (p : ℝ) (h : Obstruction V)
    (u : ℕ → ℝ)
    (hu : ∀ t : ℝ, 0 < t → ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n => u (k n)) atTop (𝓝 (V t / t^p))) :
    ¬ ∃ c : ℝ, Tendsto u atTop (𝓝 c) := by sorry

end SpinLimitsChallenge
