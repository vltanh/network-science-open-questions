module

public import MayerRatios.Gas

@[expose] public section

namespace MayerRatios

open MeasureTheory Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED CAVITY DEFINITIONS
/-- A weight on possible bonds to a distinguished test particle. -/
structure Gate {d : ℕ} (g : Space d → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  le_one : ∀ x, g x ≤ 1

def gateHalf {d : ℕ} (i : Fin d) (x : Space d) : ℝ := if 0 < x i then 1 else 0

namespace Tree

variable {ι : Type} {d : ℕ}

/-- Only the children of the root see the additional weight. -/
def tested [Fintype ι] (t : Tree ι) (f g : Space d → ℝ) (z : ι → Draw d) : ℝ :=
  t.weight f z * ∏ j, if t.parent j = none then g (z j).1 else 1

def testedMass [Fintype ι] (t : Tree ι) (f g : Space d → ℝ) :=
  ∫ z, t.tested f g z ∂sample ι f

end Tree

/-- Rooted activity coefficients with the root bonds multiplied by g. -/
def gated {d : ℕ} (f g : Space d → ℝ) (n : ℕ) : ℝ :=
  (∑' t : Tree (Fin n), t.testedMass f g) / n.factorial

def halfSeries {d : ℕ} (f : Space d → ℝ) (i : Fin d) := gated f (gateHalf i)

def stepSeries (u : ℕ → ℝ) (x : ℝ) := ∑' n, u n * x^n

def edgePressure (u : ℕ → ℝ) (x : ℝ) := ∑' n, u n * x^(n+1) / (n+1:ℝ)

/-- Coefficients of V' = L V. -/
def LogRates (V L : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (n+1:ℝ)*V (n+1) = convolution L V n

/-- Coefficients of V = 1 + x A U. -/
def Renews (V A U : ℕ → ℝ) : Prop := V 0 = 1 ∧ ∀ n, V (n+1) = convolution A U n

-- END SHARED CAVITY DEFINITIONS

end
end MayerRatios
