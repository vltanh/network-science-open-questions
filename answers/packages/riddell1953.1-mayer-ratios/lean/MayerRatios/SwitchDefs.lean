module

public import MayerRatios.BarrierDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

def c (y : ℝ) := -Real.cos y

/-- The exponential polynomial after shifting the continued pressure to the imaginary axis. -/
def W (y b : ℝ) (w : ℂ) : ℂ :=
  (Real.sinc y:ℂ)*w + c y + b + (1+2*b*(c y:ℂ))*Complex.exp (-w) +
    b*Complex.exp (-2*w)

def tangent (y : ℝ) (w : ℂ) : ℂ :=
  1 + 2*(c y:ℂ)*Complex.exp (-w) + Complex.exp (-2*w)

def admissible (y b : ℝ) := 0 ≤ b ∧ 0 < 1+2*b*c y

def enters (y b : ℝ) : Prop :=
  0 < c y ∧ 0 < b ∧ ∃ v : ℝ, Real.pi < v ∧
    1+2*b*Real.cos v = 0 ∧ Real.sinc y*v = 2*b*c y*Real.sin v

def ahead (y b : ℝ) := ∃ w : ℂ, W y b w = 0 ∧ 0 < w.re

def abscissa (y b : ℝ) := (c y+b)/Real.sinc y

def odds (y b : ℝ) := b*Real.exp (abscissa y b)/(1+2*b*c y)

/-- Critical odds for a square barrier as wide as the core. -/
def threshold : ℝ := sInf {r | ∃ y b, 0 < y ∧ y < Real.pi ∧ enters y b ∧ r = odds y b}

def ratio (p : ℝ) := (1-p)/p

def q (p x : ℝ) := ratio p * Real.exp (-x)

def T (s : ℂ) := Real.sinc s.im * s.re - c s.im

def J (p : ℝ) (s : ℂ) := (1-2*c s.im*q p s.re)*T s-q p s.re

def region (p : ℝ) : Set ℂ := {s | 0 ≤ s.im ∧ s.im ≤ Real.pi ∧ 0 ≤ T s ∧ 0 ≤ J p s}

def pair (p : ℝ) (s t : ℂ) := t*B 1 p s = s*B 1 p t

def g (p : ℝ) (s : ℂ) := s / B 1 p s

def noRight (p : ℝ) (s : ℂ) := ∀ t, pair p s t → t.re ≤ s.re

def upper := {z : ℂ | 0 < z.im}


end
end MayerRatios.Switch
