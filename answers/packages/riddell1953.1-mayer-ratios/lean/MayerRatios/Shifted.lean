module

public import MayerRatios.TestRates
public import MayerRatios.Break
public import MayerRatios.Boundary

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Test

variable {d : ℕ}

def plain (f : Space d → ℝ) := Test.rate f (fun _ => 1)

def shifted (f : Space d → ℝ) (b : Space d) := fun x => f (x+b)

def background {ι : Type} [Fintype ι] (f : Space d → ℝ) (b : Space d) (y : ι → Space d) :=
  ∏ i, (1 - f (y i+b))

/-- Rooted connected coefficient under the weight supplied by a second pin. -/
def avoid (f : Space d → ℝ) (b : Space d) (n : ℕ) :=
  (∫ x : Fin n → Space d, kernel f (fun _ => 1) x * background f b x) /
    (mass f ^ n * n.factorial)

/-- Its logarithmic derivative. -/
def escape (f : Space d → ℝ) (b : Space d) (n : ℕ) :=
  (∫ y : Option (Fin n) → Space d, block f (fun _ => 1) y * background f b y) /
    (mass f ^ (n+1) * n.factorial)

end
end MayerRatios.Away
