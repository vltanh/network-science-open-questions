module

public import MayerRatios.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Integrable nonnegative activity field. -/
structure Field {d : ℕ} (v : Space d → ℝ) : Prop where
  meas : Measurable v
  nonneg : ∀ x, 0 ≤ v x
  int : Integrable v volume

variable {d : ℕ}

/-- The field remaining after insertion at x. -/
def blocked (f v : Space d → ℝ) (x y : Space d) := v y * (1 - f (x-y))

/-- Grand canonical weight for the indicated field. -/
def weighted (f v : Space d → ℝ) {n : ℕ} (Y : Fin n → Space d) :=
  (∏ i, v (Y i)) * boltzmann f Y

def part (f v : Space d → ℝ) : ℝ :=
  ∑' n : ℕ, (∫ Y : Fin n → Space d, weighted f v Y) / n.factorial

/-- Labelled configurations, including the empty configuration. -/
abbrev Scene (d : ℕ) := (n : ℕ) × (Fin n → Space d)

def addPoint (x : Space d) (Y : Scene d) : Scene d :=
  ⟨Y.1+1,Fin.cons x Y.2⟩

def avail (f : Space d → ℝ) (Y : Scene d) (x : Space d) :=
  ∏ i, (1 - f (x - Y.2 i))

/-- Unnormalized law of particles in the field t h. -/
def ensemble (f h : Space d → ℝ) (t : ℝ) : Measure (Scene d) :=
  Measure.sum fun n : ℕ => Measure.map (Sigma.mk n)
    ((volume : Measure (Fin n → Space d)).withDensity
      fun Y => ENNReal.ofReal (t^n / n.factorial * weighted f h Y))

/-- The unnormalized insertion weight integrated against a perturbation. -/
def response (f v h : Space d → ℝ) :=
  ∫ x, h x * part f (blocked f v x)

end
end MayerRatios.Shore
