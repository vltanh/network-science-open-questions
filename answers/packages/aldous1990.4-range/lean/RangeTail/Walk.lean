module

public import RangeTail.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN WALK DEFINITIONS
namespace RangeTail

variable {V Ω : Type}

/-- Probability of a finite event under a mass function. -/
def prob [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ ω ∈ univ.filter E, μ ω

/-- A probability mass function on a finite space. -/
structure Law [Fintype Ω] (μ : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ μ ω
  total : ∑ ω, μ ω = 1

/-- A function of the observations at indices strictly less than t. -/
def Known {B : Type} (X : ℕ → Ω → V) (t : ℕ) (f : Ω → B) : Prop :=
  ∀ ω ω', (∀ i < t, X i ω = X i ω') → f ω = f ω'

/-- Unit mass at the current state. -/
def hit (x v : V) : ℕ := if x = v then 1 else 0

/-- The first observation and each deterministic restart have distribution π.
At every other step the transition probabilities are given by P. -/
def trans (π : V → ℝ) (P : V → V → ℝ) (R : ℕ → Prop) (t : ℕ) (x v : V) : ℝ :=
  if t = 0 ∨ R t then π v else P x v

/-- A stationary reversible Markov chain up to a finite horizon. The step identity
is the usual conditional transition law tested against all functions of the past. -/
structure Walk [Fintype V] [Fintype Ω] (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ)
    (π : V → ℝ) (P : V → V → ℝ) (R : ℕ → Prop) : Prop extends Law μ where
  stationaryLaw : Law π
  rowLaw : ∀ x, Law (P x)
  balance : ∀ x y, π x * P x y = π y * P y x
  step : ∀ t < m, ∀ f : Ω → ℝ, Known X t f → ∀ v,
    ∑ ω, μ ω * f ω * (hit (X t ω) v : ℝ) =
      ∑ ω, μ ω * f ω * trans π P R t (X (t-1) ω) v

/-- Local time in the first m observations, including time zero. -/
def visits (X : ℕ → Ω → V) (m : ℕ) (ω : Ω) (v : V) : ℕ :=
  ∑ i ∈ range m, hit (X i ω) v

/-- The number of distinct states observed. -/
def discovered (X : ℕ → Ω → V) (m : ℕ) (ω : Ω) : ℕ :=
  ((range m).image fun i => X i ω).card

/-- Probability that a Poisson variable with parameter s is strictly below k. -/
def cdf (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range k, Real.exp (-s) * s ^ j / (j.factorial : ℝ)

/-- Mean shortage relative to a cap k for a Poisson variable. -/
def shortage (k : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range k, cdf (j+1) s

/-- Mean capped Poisson count. -/
def poissonCap (k : ℕ) (s : ℝ) : ℝ := k - shortage k s

/-- Excess of a capped count over the tangent at a to the mean capped Poisson count. -/
def gap (k : ℕ) (a : ℝ) (x : ℕ) : ℝ :=
  (min k x : ℕ) - (poissonCap k a + cdf k a * ((x : ℝ) - a))

/-- Weighted sum of excesses for vertex dependent caps and tangency points. -/
def excess [Fintype V] (X : ℕ → Ω → V) (m : ℕ) (k : V → ℕ)
    (a w : V → ℝ) (ω : Ω) : ℝ := ∑ v, w v * gap (k v) (a v) (visits X m ω v)

/-- Relative entropy on a finite space, used when ν is absolutely continuous with respect to μ. -/
def entropy [Fintype Ω] (ν μ : Ω → ℝ) : ℝ := ∑ ω, ν ω * Real.log (ν ω / μ ω)

/-- Excess in mean capped count over the Poisson law at the same mean. -/
def capDiff [Fintype Ω] (ν : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (k : ℕ) (v : V) : ℝ :=
  (∑ ω, ν ω * (min k (visits X m ω v) : ℕ)) -
    poissonCap k (∑ ω, ν ω * (visits X m ω v : ℝ))

end RangeTail
-- END WALK DEFINITIONS
