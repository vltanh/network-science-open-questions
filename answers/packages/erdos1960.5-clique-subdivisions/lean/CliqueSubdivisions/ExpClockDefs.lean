module

public import CliqueSubdivisions.ArrivalRates
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

local instance unitProbability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

def law : Measure Ω :=
  Measure.infinitePi (fun _ : ℕ × ℕ => expMeasure 1)

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- Number of arrivals up to and including t, with value zero if the clock fails to escape. -/
def count (d : ℕ) (t : ℝ) (ω : Ω) :=
  if h : ∃ k : ℕ, intensity d t < Γ d (k+1) ω then Nat.find h else 0

/-- A positive arrival index is attained at t. -/
def JumpAt (d : ℕ) (t : ℝ) (ω : Ω) : Prop :=
  ∃ k : ℕ, Γ d (k+1) ω = intensity d t

/-- Local behavior of a simple counting path on the whole real line. -/
structure SimplePath (d : ℕ) (ω : Ω) : Prop where
  mono : Monotone (fun t => count d t ω)
  right : ∀ t : ℝ, ∃ s : ℝ, t < s ∧ ∀ u ∈ Set.Ico t s, count d u ω = count d t ω
  left : ∀ t : ℝ, ∃ s : ℝ, s < t ∧ ∀ u ∈ Set.Ico s t,
    count d u ω + (if JumpAt d t ω then 1 else 0) = count d t ω
  origin : count d 0 ω = 0 ∧ ¬ JumpAt d 0 ω

/-- Regular clocks and paths with no arrival at the deterministic endpoint T. -/
structure Regular (T : ℝ) (ω : Ω) : Prop where
  strict : ∀ d : ℕ, StrictMono (fun b => Γ d b ω)
  escape : ∀ d : ℕ, Tendsto (fun b => Γ d b ω) atTop atTop
  threshold : ∀ d b t, Γ d b ω ≤ intensity d t ↔ b ≤ count d t ω
  paths : ∀ d : ℕ, 4 ≤ d → SimplePath d ω
  endpoint : ∀ d : ℕ, 4 ≤ d → ¬ JumpAt d T ω
  separate : ∀ d e : ℕ, 4 ≤ d → 4 ≤ e → d ≠ e → ∀ t : ℝ, JumpAt d t ω → ¬ JumpAt e t ω

end CliqueSubdivisions.Arrival.Exponential
