module

public import MayerRatios.ThresholdArc
public import MayerRatios.Tridiagonal
public import MayerRatios.ThresholdRadius
public import MayerRatios.ThresholdPrimitive
public import MayerRatios.SmoothOrder

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold

lemma Threshold.curve {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ u D : ℝ → ℝ, Arc a (F τ) u D ∧ residue a (F τ) D ∧
    (∀ n, moment (thresholdGas τ) n = integralMoment a D n) ∧
    D 0 = (radius (thresholdGas τ))⁻¹ := by
  obtain ⟨hf,hg,hd,_⟩ := thresholdTransform ht
  obtain ⟨u,D,hc⟩ := thresholdArc ht hd
  have hr : residue a (F τ) D := residueFormula hg hc
  have hm := moments_eq ht hc hr
  exact ⟨u,D,hc,hr,hm,radius_exact hf ht.pos hc hm⟩

/-- The moment integral on a strictly decreasing curve for monotone gap weights. -/
theorem monotoneMoments {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    Repulsive (thresholdGas τ) ∧
    ∃ D : ℝ → ℝ, ContinuousOn D (Set.Icc 0 (Real.pi / a)) ∧
      StrictAntiOn D (Set.Icc 0 (Real.pi / a)) ∧
      D 0 = (radius (thresholdGas τ))⁻¹ ∧ D (Real.pi / a) = 0 ∧
      ∀ n : ℕ, moment (thresholdGas τ) n =
        (∫ y in Set.Icc 0 (Real.pi / a), D y ^ (n+1)) / Real.pi := by
  obtain ⟨u,D,hc,_,hm,hr⟩ := curve ht
  exact ⟨(thresholdTransform ht).1,D,hc.contD,hc.anti,hr,hc.last,hm⟩

/-- All the Hankel tests are strictly positive for nonzero polynomials. -/
theorem monotoneHankel {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ)
    (m : ℕ) (c : Fin m → ℝ) (hc : c ≠ 0) :
    0 < hankel (moment (thresholdGas τ)) m c := by
  obtain ⟨u,D,hu,_,hm,_⟩ := curve ht
  exact definite (thresholdTransform ht).1 hu hm m c hc

/-- Orthonormal polynomials give a bounded symmetric tridiagonal representation. -/
theorem monotoneJacobi {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ J, JacobiModel (moment (thresholdGas τ)) (radius (thresholdGas τ))⁻¹ J := by
  obtain ⟨u,D,hc,_,hm,hr⟩ := curve ht
  rw [← hr]
  refine jacobiFromSquares ?_ (monotoneHankel ht) ?_
  · rw [Jacobi.moment_eq_raw (thresholdTransform ht).1,
      Variation.raw_zero (thresholdTransform ht).1]
  intro m c
  rw [funext hm]
  exact square_bound hc m c

end
end MayerRatios
