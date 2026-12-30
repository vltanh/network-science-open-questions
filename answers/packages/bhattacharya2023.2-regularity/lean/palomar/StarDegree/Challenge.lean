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

end StarDegree
-- END SHARED DEFINITIONS

open StarDegree
open scoped Classical

namespace StarDegreeChallenge

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → Ω → ℝ}

theorem rows (h : KernelOK μ W) :
    AEStronglyMeasurable (degree μ W) μ ∧
    ∀ᵐ x ∂μ, Integrable (W x) μ ∧ degree μ W x ∈ Icc (0 : ℝ) 1 := by sorry

theorem brackets (h : KernelOK μ W) :
    0 ≤ essInf (degree μ W) μ ∧
    (∀ᵐ x ∂μ, degree μ W x ∈ Icc (essInf (degree μ W) μ) (essSup (degree μ W) μ)) ∧
    essSup (degree μ W) μ ≤ 1 := by sorry

theorem envelope (h : KernelOK μ W) (p : ℕ) :
    ∀ᵐ x ∂μ, profile μ W p x ∈ Icc
      (degree μ W x ^ p + p * (degree μ W x * essInf (degree μ W) μ ^ (p-1)))
      (degree μ W x ^ p + p * (degree μ W x * essSup (degree μ W) μ ^ (p-1))) := by sorry

theorem endpoints (h : KernelOK μ W) (p : ℕ) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W p x ∈ Icc l u) :
    let a := essInf (degree μ W) μ
    let b := essSup (degree μ W) μ
    b ^ p + p * (b * a ^ (p-1)) ≤ u ∧ l ≤ a ^ p + p * (a * b ^ (p-1)) := by sorry

theorem quadratic (h : KernelOK μ W) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W 2 x ∈ Icc l u) :
    essSup (degree μ W) μ ^ 2 - essInf (degree μ W) μ ^ 2 ≤ u - l := by sorry

theorem cubic (h : KernelOK μ W) {l u : ℝ}
    (hf : ∀ᵐ x ∂μ, profile μ W 3 x ∈ Icc l u) :
    (essSup (degree μ W) μ - essInf (degree μ W) μ) ^ 3 ≤ u - l := by sorry

theorem constantProfile (h : KernelOK μ W) (p : ℕ)
    (hd : Flat μ (degree μ W)) : Flat μ (profile μ W p) := by sorry

theorem twoStar (h : KernelOK μ W) :
    Flat μ (profile μ W 2) ↔ Flat μ (degree μ W) := by sorry

theorem threeStar (h : KernelOK μ W) :
    Flat μ (profile μ W 3) ↔ Flat μ (degree μ W) := by sorry

theorem positiveMinimum (h : KernelOK μ W) (p : ℕ) (hp : 2 ≤ p)
    (hf : Flat μ (profile μ W p)) (hn : ¬Flat μ (degree μ W)) :
    0 < essInf (degree μ W) μ := by sorry

theorem crossing (p : ℕ) (hp : 4 ≤ p) :
    ∃ z : ℝ, 2 < z ∧ z < p ∧ boundary p z = 0 := by sorry

theorem splitKernel (a : ℝ) :
    KernelOK unitMeasure (StarDegree.split a) ∧
    ∀ x y, StarDegree.split a x y = StarDegree.split a y x := by sorry

theorem splitDegree {a : ℝ} (ha : 0 < a) (hb : a < 1) (x : ℝ) :
    degree unitMeasure (StarDegree.split a) x = if x ≤ a then 1 - a else a := by sorry

theorem splitVaries {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) :
    ¬Flat unitMeasure (degree unitMeasure (StarDegree.split a)) := by sorry

theorem splitProfile (p : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < 1) (x : ℝ) :
    profile unitMeasure (StarDegree.split a) p x =
      if x ≤ a then (1-a)^p + p * ((1-a) * a^(p-1))
      else a^p + p * (a * (1-a)^(p-1)) := by sorry

theorem witness (p : ℕ) (hp : 4 ≤ p) :
    ∃ W : ℝ → ℝ → ℝ, KernelOK unitMeasure W ∧ (∀ x y, W x y = W y x) ∧
      Flat unitMeasure (profile unitMeasure W p) ∧ ¬Flat unitMeasure (degree unitMeasure W) := by sorry

theorem classification (p : ℕ) (hp : 2 ≤ p) :
    (∀ W : ℝ → ℝ → ℝ, KernelOK unitMeasure W → (∀ x y, W x y = W y x) →
      Flat unitMeasure (profile unitMeasure W p) → Flat unitMeasure (degree unitMeasure W)) ↔
      p ≤ 3 := by sorry

end StarDegreeChallenge
