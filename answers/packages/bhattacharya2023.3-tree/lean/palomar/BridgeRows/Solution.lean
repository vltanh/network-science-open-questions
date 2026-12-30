module

public import BridgeRows.Colors

public section
open MeasureTheory Filter Finset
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
    g * |u-v| ≤ |x-y| ∧ g^2 * |u-v| ≤ (x-y)^2 := by
  exact BridgeRows.gapPoint hu hv ha hb hg hx hy

theorem separated (h : Rows μ w A B c g L) {i j : I} (hij : i ≠ j) :
    g^3 ≤ L * ‖B i - B j‖^2 := by
  exact BridgeRows.separated h hij

theorem descent [Fintype I] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) (r : I → H) :
    ∃ z, (∑ i, inner ℝ (r i) (v z i - b i)) ≤ 0 := by
  exact BridgeRows.descent e r

theorem update [Fintype I] (r h : I → H)
    (hb : ∀ i, ‖h i‖ ≤ M) (hs : (∑ i, inner ℝ (r i) (h i)) ≤ 0) :
    loss (fun i => r i + h i) ≤ loss r + Fintype.card I * M^2 := by
  exact BridgeRows.update r h hb hs

theorem compress [Fintype I] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) (m : ℕ) :
    ∃ (tag : I → Fin m → S) (a : I → H),
      (∀ i j, tag i = tag j → a i = a j) ∧
      loss (residual b a m) ≤ m * (Fintype.card I : ℝ) * M^2 := by
  exact BridgeRows.compress e m

theorem survivors [Fintype I] (r : I → H) {u : ℝ} (hu : 0 < u)
    (hr : 2 * loss r ≤ Fintype.card I * u) :
    Fintype.card I ≤ 2 * (univ.filter (fun i => ‖r i‖^2 < u)).card := by
  exact BridgeRows.survivors r hu hr

theorem collision {x y z : H} {m : ℕ} {d : ℝ}
    (hx : ‖z - (m : ℝ) • x‖^2 < (m : ℝ)^2 * d / 4)
    (hy : ‖z - (m : ℝ) • y‖^2 < (m : ℝ)^2 * d / 4) (hm : 0 < m) :
    ‖x-y‖^2 < d := by
  exact BridgeRows.collision hx hy hm

theorem packing [Fintype I] [Fintype S] [IsProbabilityMeasure ν] [CompleteSpace H]
    (e : Encoding ν b letter v M) {d : ℝ} (hd : 0 < d)
    (hs : ∀ i j, i ≠ j → d ≤ ‖b i - b j‖^2)
    {m : ℕ} (hm : 0 < m) (hm' : 8*M^2 ≤ (m : ℝ)*d) :
    Fintype.card I ≤ 2 * Fintype.card S ^ m := by
  exact BridgeRows.packing e hd hs hm hm'

theorem rowBound [Fintype I] [Fintype S] [IsProbabilityMeasure ν]
    (h : Rows μ w A B c g L)
    {V : Z → I → Lp ℝ 2 μ} (e : Encoding ν B letter V M)
    {m : ℕ} (hm : 0 < m) (hm' : 8*L*M^2 ≤ (m : ℝ)*g^3) :
    Fintype.card I ≤ 2 * Fintype.card S ^ m := by
  exact BridgeRows.rowBound h e hm hm'

theorem diagonal [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : Y → H} (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) ≤ c) :
    ∀ᵐ x ∂μ, ‖f x‖^2 ≤ c := by
  exact BridgeRows.diagonal hf hp

theorem equality [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : Y → H} (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) ≤ c) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) = c → f x = f y := by
  exact BridgeRows.equality hf hp

theorem doubleStar {r : ℝ} (hr : 0 < r) :
    let a := 2*r
    let b := 2*r+3
    let z := -(1/r)
    (a+b+1)*z + (a*(a+1)+b*(b+1))/2*z^2 + a*b*z^3 = 0 := by
  exact BridgeRows.doubleStar hr

end BridgeRowsChallenge
