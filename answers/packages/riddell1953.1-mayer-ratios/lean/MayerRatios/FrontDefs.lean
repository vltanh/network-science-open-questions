module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {n : ℕ}

/-- The absolute connected kernel with a distinguished root. -/
def pinnedK (f : Space d → ℝ) (x : Space d) (Y : Fin n → Space d) :=
  (-1:ℝ)^n * connectedKernel (Fin n) f (fun j => Y j - x)

/-- The integral for inserting a particle at x in the field v. -/
def atRoot (f v : Space d → ℝ) (x : Space d) (n : ℕ) :=
  (∫ Y : Fin n → Space d, pinnedK f x Y * ∏ i, v (Y i)) / n.factorial

def controlled (f v : Space d → ℝ) (M : ℝ) :=
  ∀ x, Summable (atRoot f v x) ∧ ∑' n, atRoot f v x n ≤ M

def mild (v : Space d → ℝ) :=
  Measurable v ∧ (∀ x, 0 ≤ v x) ∧ ∃ M : ℝ, ∀ x, v x ≤ M

def transfer (f a b : Space d → ℝ) (x : Space d) :=
  a x * Real.exp (∫ y, f (x-y)*b y)

/-- Positive Taylor section of the negative logarithm. -/
def headSum (f : Space d → ℝ) (A : Set (Space d)) (t : ℝ) (N : ℕ) :=
  ∑ n ∈ range (N+1), |clusterCoeff f A n| * t^n

end
end MayerRatios.Front
