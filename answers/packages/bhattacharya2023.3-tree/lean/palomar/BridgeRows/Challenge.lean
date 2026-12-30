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

open BridgeRows
open scoped Classical RealInnerProductSpace

namespace BridgeRowsChallenge

variable {I Y Z S H : Type} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure Y} {ν : Measure Z} {w A : I → Y → ℝ} {B : I → Lp ℝ 2 μ}
  {c g L M : ℝ} {b : I → H} {letter : Z → I → S} {v : Z → I → H}

theorem gapPoint {u v a b x y c g : ℝ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (ha : g ≤ a) (hb : g ≤ b) (hg : 0 < g)
    (hx : u*a+x = c) (hy : v*b+y = c) :
    g * |u-v| ≤ |x-y| ∧ g^2 * |u-v| ≤ (x-y)^2 := by sorry

theorem separated (h : Rows μ w A B c g L) {i j : I} (hij : i ≠ j) :
    g^3 ≤ L * ‖B i - B j‖^2 := by sorry

theorem descent [Fintype I] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) (r : I → H) :
    ∃ z, (∑ i, inner ℝ (r i) (v z i - b i)) ≤ 0 := by sorry

theorem update [Fintype I] (r h : I → H)
    (hb : ∀ i, ‖h i‖ ≤ M) (hs : (∑ i, inner ℝ (r i) (h i)) ≤ 0) :
    loss (fun i => r i + h i) ≤ loss r + Fintype.card I * M^2 := by sorry

theorem compress [Fintype I] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) (m : ℕ) :
    ∃ (tag : I → Fin m → S) (a : I → H),
      (∀ i j, tag i = tag j → a i = a j) ∧
      loss (residual b a m) ≤ m * (Fintype.card I : ℝ) * M^2 := by sorry

theorem survivors [Fintype I] (r : I → H) {u : ℝ} (hu : 0 < u)
    (hr : 2 * loss r ≤ Fintype.card I * u) :
    Fintype.card I ≤ 2 * (univ.filter (fun i => ‖r i‖^2 < u)).card := by sorry

theorem collision {x y z : H} {m : ℕ} {d : ℝ}
    (hx : ‖z - (m : ℝ) • x‖^2 < (m : ℝ)^2 * d / 4)
    (hy : ‖z - (m : ℝ) • y‖^2 < (m : ℝ)^2 * d / 4) (hm : 0 < m) :
    ‖x-y‖^2 < d := by sorry

theorem packing [Fintype I] [Fintype S] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) {d : ℝ} (hd : 0 < d)
    (hs : ∀ i j, i ≠ j → d ≤ ‖b i - b j‖^2)
    {m : ℕ} (hm : 0 < m) (hm' : 8*M^2 ≤ (m : ℝ)*d) :
    Fintype.card I ≤ 2 * Fintype.card S ^ m := by sorry

theorem rowBound [Fintype I] [Fintype S] [IsProbabilityMeasure ν]
    (h : Rows μ w A B c g L)
    {V : Z → I → Lp ℝ 2 μ} (e : Encoding ν B letter V M)
    {m : ℕ} (hm : 0 < m) (hm' : 8*L*M^2 ≤ (m : ℝ)*g^3) :
    Fintype.card I ≤ 2 * Fintype.card S ^ m := by sorry

theorem diagonal [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : Y → H} (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) ≤ c) :
    ∀ᵐ x ∂μ, ‖f x‖^2 ≤ c := by sorry

theorem equality [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : Y → H} (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) ≤ c) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) = c → f x = f y := by sorry

theorem doubleStar {r : ℝ} (hr : 0 < r) :
    let a := 2*r
    let b := 2*r+3
    let z := -(1/r)
    (a+b+1)*z + (a*(a+1)+b*(b+1))/2*z^2 + a*b*z^3 = 0 := by sorry

end BridgeRowsChallenge
