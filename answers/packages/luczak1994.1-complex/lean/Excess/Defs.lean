module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Filter Set Topology
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Excess

def singles (r : ℝ) : ℝ := 5*r / ((6*r-5)*(6*r-1))

def diff (m : ℕ → ℝ) (r : ℕ) := m (r+1) - m r

def mass (T : ℕ → ℝ → ℝ) (x : ℝ) (r : ℕ) := T r x - T (r+1) x

def rate (T : ℕ → ℝ → ℝ) (r : ℕ) (x y : ℝ) :=
  (T (r+1) y - T (r+1) x) / (T 3 y - T 3 x)

/-- Bounds and drift of the conditional component counts at fixed total excess. -/
structure Profile (m : ℕ → ℝ) : Prop where
  zero : m 0 = 0
  one : m 1 = 1
  two : m 2 = 82/77
  three : m 3 = 1 + 1130/17017
  lower : ∀ r : ℕ, 0 < r → 1 ≤ m r
  drift : ∀ r : ℕ, 3 ≤ r →
    (6*(r:ℝ)+1)*(6*(r:ℝ)+5)*diff m r ≤ 5 - 36*(2*(r:ℝ)-3)*singles r

/-- Survival probabilities for the total excess and a mixture of conditional means. -/
structure Mixture (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ) : Prop where
  full : ∀ x, T 0 x = 1
  pos : ∀ x r, 0 < mass T x r
  tail : ∀ x, Tendsto (fun r => T r x) atTop (𝓝 0)
  mean : ∀ x, HasSum (fun r => m r * mass T x r) (I x)

/-- The derivative of each positive-index survival function is a positive density. -/
structure Density (T f : ℕ → ℝ → ℝ) : Prop where
  derivative : ∀ i x, HasDerivAt (T (i+1)) (f (i+1) x) x
  pos : ∀ i x, 0 < f (i+1) x
  ratios : ∀ i j : ℕ, i < j → StrictMono (fun x => f (j+1) x / f (i+1) x)

def StrictPeakCondition (I : ℝ → ℝ) :=
  ∀ x y z : ℝ, x < y → y < z → I x < I y ∨ I z < I y

def Shape (I : ℝ → ℝ) :=
  ∃ a b : ℝ, a < b ∧ I a = 1 ∧ 1 < I b ∧
    StrictMonoOn I (Iic b) ∧ StrictAntiOn I (Ici b) ∧
    (∀ x, I x < 1 ↔ x < a) ∧ (∀ x, 1 < I x ↔ a < x)

end Excess
-- END SHARED DEFINITIONS
