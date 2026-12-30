module

public import BridgeRows.Packing
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
open MeasureTheory Filter Finset
open scoped RealInnerProductSpace
open scoped Classical
noncomputable section

namespace BridgeRows

variable {Y H : Type} [MeasurableSpace Y] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {μ : Measure Y} {c : ℝ}

/-- The inner product bound holds on the diagonal almost everywhere. See `lem:diagonal`. -/
theorem diagonal [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : Y → H} (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) ≤ c) :
    ∀ᵐ x ∂μ, ‖f x‖^2 ≤ c := by
  have h : ∀ᵐ x ∂μ, f x ∈ (μ.map f).support :=
    ae_of_ae_map hf (p := fun y => y ∈ (μ.map f).support) Measure.support_mem_ae
  filter_upwards [h, hp] with x hx hb
  let E := {y : H | inner ℝ (f x) y ≤ c}
  have hc : IsClosed E :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hE : E ∈ ae (μ.map f) :=
    (ae_map_iff hf (p := fun y => y ∈ E) hc.measurableSet).mpr hb
  rw [← real_inner_self_eq_norm_sq]
  exact Measure.support_subset_of_isClosed hc hE hx

/-- Pairs attaining the upper bound share their feature vector almost everywhere. See `lem:equality`. -/
theorem equality [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : Y → H} (hf : AEMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) ≤ c) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, inner ℝ (f x) (f y) = c → f x = f y := by
  have h := diagonal hf hp
  filter_upwards [h] with x hx
  filter_upwards [h] with y hy
  intro he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_sub_sq_real (f x) (f y)]

/-- The distance polynomial vanishes for a family of double stars. See `lem:double`. -/
theorem doubleStar {r : ℝ} (hr : 0 < r) :
    let a := 2*r
    let b := 2*r+3
    let z := -(1/r)
    (a+b+1)*z + (a*(a+1)+b*(b+1))/2*z^2 + a*b*z^3 = 0 := by
  dsimp
  field_simp
  ring

end BridgeRows
