module

public import MayerRatios.RodsConvexDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Islands

abbrev Label := (ℝ × ℝ) × ℝ

def marks (A : Sites) : Measure Label :=
  (A.map fun p => ENNReal.ofReal p.2 •
    (volume.restrict (Set.Ico (0:ℝ) 1)).map (Prod.mk p)).sum

def u (m : ℕ) := 1 / ((m:ℝ)+1)

def attach (m : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1+u m)*p.1, (1+u m)*p.1 + u m ^ 2 * p.2)

def spread (m : ℕ) (s : Label) : Axis :=
  fun _ => (1+u m)*s.1.1 + u m ^ 2 * s.1.2 * s.2

def base (s : Label) : Axis := fun _ => s.1.1

def region (A : Sites) : Set Axis := {x | ∃ p ∈ A, x 0 ∈ Set.Ico p.1 p.2}

end Islands

end
end MayerRatios.Rods
