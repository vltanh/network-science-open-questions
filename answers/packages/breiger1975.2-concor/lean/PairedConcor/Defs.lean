module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace PairedConcor

variable {D I : Type} [Fintype D] [Fintype I]

/-- Inner product of columns. -/
def cross (X : Matrix D I ℝ) (i j : I) : ℝ := ∑ k, X k i * X k j

/-- Squared column norm. -/
def mass (X : Matrix D I ℝ) (i : I) : ℝ := cross X i i

/-- Gram matrix of the columns after normalization. -/
def cosine (X : Matrix D I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => cross X i j / (√(mass X i) * √(mass X j))

/-- Subtract the mean of each column. -/
def center (X : Matrix D I ℝ) : Matrix D I ℝ :=
  Matrix.of fun k i => X k i - (∑ l, X l i) / Fintype.card D

/-- Pearson correlations of the columns. -/
def pearson (X : Matrix D I ℝ) : Matrix I I ℝ := cosine (center X)

/-- Every Pearson denominator is positive. -/
def Valid (X : Matrix D I ℝ) : Prop := ∀ i, 0 < mass (center X) i

/-- A real correlation matrix. -/
def Corr (R : Matrix I I ℝ) : Prop := R.PosSemidef ∧ ∀ i, R i i = 1

/-- The permutation sends each column to its negative. -/
def Paired (R : Matrix I I ℝ) (p : Equiv.Perm I) : Prop := ∀ k i, R k (p i) = -R k i

/-- Zero column sums. -/
def Centered (R : Matrix I I ℝ) : Prop := ∀ i, ∑ k, R k i = 0

/-- The frame potential. -/
def energy (R : Matrix I I ℝ) : ℝ := ∑ i, mass R i

/-- The matrix identity characterizing stationary correlations for cosine iteration. -/
def Stationary (R : Matrix I I ℝ) : Prop :=
  ∀ i j, cross R i j = mass R i * R i j

/-- Entrywise convergence with a common geometric error bound. -/
def Geometric (A : ℕ → Matrix I I ℝ) (S : Matrix I I ℝ) : Prop :=
  (∀ i j, Tendsto (fun t => A t i j) atTop (𝓝 (S i j))) ∧
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ t i j, |A t i j - S i j| ≤ C * r ^ t

/-- A sign vector represented in real coordinates. -/
def Signs (s : I → ℝ) : Prop := ∀ i, s i ^ 2 = 1

/-- Outer product of a sign vector. -/
def pattern (s : I → ℝ) : Matrix I I ℝ := Matrix.of fun i j => s i * s j

/-- Correlations of the positive and negative coordinate vectors. -/
def axes (J : Type) [DecidableEq J] : Matrix (J × Bool) (J × Bool) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then (if i.2 = j.2 then 1 else -1) else 0

/-- Sharp signed lower bound for a balanced Pearson step when
the input lower bound d satisfies 0 < d ≤ 1 and 11d² + 6d ≥ 1. -/
def balancedFloor (d : ℝ) : ℝ :=
  min (2*d / (1 + d^2)) ((7*d^2 + 10*d - 1) / (11*d^2 + 2*d + 3))

end PairedConcor
