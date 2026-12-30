module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section
open MeasureTheory Filter Finset
open scoped Classical RealInnerProductSpace
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace BridgeRows

variable {I Y Z S H : Type} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def difference (μ : Measure Y) (f g : Y → ℝ) := ∫ y, |f y - g y| ∂μ

/-- A family of binary rows in a constant two-point profile. -/
structure Rows (μ : Measure Y) (w A : I → Y → ℝ) (B : I → Lp ℝ 2 μ) (c g L : ℝ) : Prop where
  gap : 0 < g
  slope : 0 < L
  integ : ∀ i, Integrable (w i) μ
  binary : ∀ i, ∀ᵐ y ∂μ, w i y = 0 ∨ w i y = 1
  distinct : ∀ i j, i ≠ j → ¬ (w i =ᵐ[μ] w j)
  lower : ∀ i, ∀ᵐ y ∂μ, g ≤ A i y
  flat : ∀ i, ∀ᵐ y ∂μ, w i y * A i y + B i y = c
  variation : ∀ i j, ∀ᵐ y ∂μ, |B i y - B j y| ≤ L * difference μ (w i) (w j)

/-- Hilbert vectors represented as means of functions of a finite code. -/
structure Encoding (ν : Measure Z) (b : I → H) (letter : Z → I → S)
    (v : Z → I → H) (M : ℝ) : Prop where
  same : ∀ z i j, letter z i = letter z j → v z i = v z j
  bound : ∀ z i, ‖v z i - b i‖ ≤ M
  integ : ∀ i, Integrable (fun z => v z i) ν
  mean : ∀ i, (∫ z, v z i ∂ν) = b i

def loss [Fintype I] (r : I → H) : ℝ := ∑ i, ‖r i‖ ^ 2

def residual (b a : I → H) (m : ℕ) (i : I) : H := a i - (m : ℝ) • b i

end BridgeRows
-- END SHARED DEFINITIONS
