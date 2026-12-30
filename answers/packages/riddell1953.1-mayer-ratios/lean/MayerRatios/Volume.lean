module

public import MayerRatios.GraphGas

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {ι : Type}

-- BEGIN SHARED VOLUME DEFINITIONS
/-- All pairs of distinct particles carry the physical Boltzmann factor. -/
def boltzmann [Fintype ι] (f : Space d → ℝ) (x : ι → Space d) :=
  ∏ e ∈ (⊤ : SimpleGraph ι).edgeFinset, (1 - f (x e.out.1 - x e.out.2))

def inside [Fintype ι] (D : Set (Space d)) (x : ι → Space d) : ℝ :=
  ∏ j, D.indicator (fun _ => (1:ℝ)) (x j)

/-- The grand partition coefficients in a finite region. -/
def gasCoeff (f : Space d → ℝ) (D : Set (Space d)) (n : ℕ) :=
  (∫ x : Fin n → Space d, inside D x * boltzmann f x) / n.factorial

def gasSum (f : Space d → ℝ) (D : Set (Space d)) (z : ℂ) :=
  ∑' n, (gasCoeff f D n : ℂ) * z^n

/-- Connected coefficient before dividing by the region volume. -/
def clusterCoeff (f : Space d → ℝ) (D : Set (Space d)) : ℕ → ℝ
  | 0 => 0
  | n+1 => (∫ x : Option (Fin n) → Space d, inside D x *
      connectedKernel (Fin n) f (fun j => x (some j) - x none)) / (n+1).factorial

def clusterSum (f : Space d → ℝ) (D : Set (Space d)) (z : ℂ) :=
  ∑' n, (clusterCoeff f D n : ℂ) * z^n

/-- Cubes with side length N, based at the origin. -/
def cube (d N : ℕ) : Set (Space d) := Set.Icc 0 (fun _ => (N:ℝ))

-- END SHARED VOLUME DEFINITIONS

end
end MayerRatios
