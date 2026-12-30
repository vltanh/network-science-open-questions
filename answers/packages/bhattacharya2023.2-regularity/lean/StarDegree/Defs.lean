module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp

@[expose] public section
open MeasureTheory Filter Set Function Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StarDegree

variable {Ω : Type} [MeasurableSpace Ω]

def KernelOK (μ : Measure Ω) (W : Ω → Ω → ℝ) : Prop :=
  AEStronglyMeasurable (uncurry W) (μ.prod μ) ∧
    ∀ᵐ z ∂μ.prod μ, W z.1 z.2 ∈ Icc (0 : ℝ) 1

def degree (μ : Measure Ω) (W : Ω → Ω → ℝ) (x : Ω) : ℝ := ∫ y, W x y ∂μ

def profile (μ : Measure Ω) (W : Ω → Ω → ℝ) (p : ℕ) (x : Ω) : ℝ :=
  degree μ W x ^ p + p * (∫ y, W x y * degree μ W y ^ (p-1) ∂μ)

def Flat (μ : Measure Ω) (g : Ω → ℝ) : Prop :=
  ∃ c : ℝ, ∀ᵐ x ∂μ, g x = c

def boundary (p : ℕ) (z : ℝ) : ℝ :=
  z ^ p + p * z - (1 + p * z ^ (p-1))

def unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

def split (a x y : ℝ) : ℝ :=
  if x ≤ a then (if a < y then 1 else 0) else (if y ≤ a then 1 else 0)

def action (μ : Measure Ω) (W : Ω → Ω → ℝ) (g : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, W x y * g y ∂μ

def UnitRange (μ : Measure Ω) (g : Ω → ℝ) : Prop :=
  AEStronglyMeasurable g μ ∧ ∀ᵐ x ∂μ, g x ∈ Icc (0 : ℝ) 1

def SymmetricAE (μ : Measure Ω) (W : Ω → Ω → ℝ) : Prop :=
  ∀ᵐ z ∂μ.prod μ, W z.1 z.2 = W z.2 z.1

end StarDegree
-- END SHARED DEFINITIONS
