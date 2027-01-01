module

public import Entrance.Overshoot

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

variable {J : Set ℝ}

theorem density_tilt {v : ℝ≥0} (hv : v ≠ 0) (a z y : ℝ) :
    gaussianPDFReal (-(a*v)-z) v y * Real.exp (2*a*y) =
      Real.exp (-(2*a*z)) * gaussianPDFReal (a*v-z) v y := by
  have h : (v:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  unfold gaussianPDFReal
  rw [mul_assoc _ (Real.exp _) (Real.exp _), mul_left_comm (Real.exp _),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem tilt {v : ℝ≥0} (hv : v ≠ 0) (a z : ℝ) (hJ : MeasurableSet J) :
    (∫ y, J.indicator (fun y => Real.exp (2*a*y)) y ∂gaussianReal (-(a*v)-z) v) =
      Real.exp (-(2*a*z)) * (gaussianReal (a*v-z) v).real J := by
  rw [← integral_indicator_one hJ, integral_gaussianReal_eq_integral_smul hv,
    integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ J
  · simpa only [Set.indicator_of_mem hx, smul_eq_mul, Pi.one_apply, mul_one] using
      density_tilt hv a z x
  · simp [hx]

theorem reflect_integral [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    (hJ : MeasurableSet J) (hpos : J ⊆ Set.Ioi 0) (hu : 0 < u) (hz : 0 < z)
    (hc : ∀ᵐ ω ∂μ, ContinuousAt (balance a J) (line B a ω u - z)) :
    μ.real (crosses (line B a) z u ∩ {ω | z - line B a ω u ∈ J}) =
      Real.exp (-(2*a*z)) * (gaussianReal (a*u-z) ⟨u,hu.le⟩).real J := by
  let H := crosses (line B a) z u
  let g := J.indicator (fun y => Real.exp (2*a*y))
  let X := fun ω => line B a ω u - z
  let F := {ω | z - line B a ω u ∈ J}
  let E := H ∩ F
  have hg : Measurable g := Measurable.indicator (by fun_prop) hJ
  have hH : MeasurableSet H := crosses_measurable hu.le (fun w _ => line_meas h a w)
    (fun ω _ _ => (line_cont h a ω).continuousWithinAt)
  have hF : MeasurableSet F :=
    (measurable_const.sub (line_meas h a u) : Measurable (fun ω => z - line B a ω u)) hJ
  have hE : MeasurableSet E := hH.inter hF
  have hl : HasLaw X (gaussianReal (-(a*u)-z) ⟨u,hu.le⟩) μ :=
    gaussianReal_sub_const (line_law h hu.le a) z
  have hi : Integrable (g ∘ X) μ :=
    int_of_law hl hg ((integrable_exp_mul_gaussianReal _).indicator hJ) rfl
  have hab : H.indicator (fun ω => balance a J (X ω)) =
      E.indicator (fun _ => (1 : ℝ)) - g ∘ X := by
    ext ω
    change H.indicator _ ω = E.indicator _ ω - g (X ω)
    by_cases hh : ω ∈ H
    · rw [Set.indicator_of_mem hh, balance]
      have hh₁ : ω ∈ E ↔ -X ω ∈ J := by simp [E, F, hh, X]
      simp only [Set.indicator, hh₁, g]
    · have hn : X ω ∉ J := fun hx =>
        hh ⟨u,⟨hu.le,le_rfl⟩,sub_pos.mp (hpos hx)⟩
      have hn' : ω ∉ E := fun hx => hh hx.1
      simp [hh, hn, hn', g]
  have hh := passage h hJ hpos hu hz hc
  rw [← integral_indicator hH] at hh
  change (∫ ω, H.indicator (fun ω => balance a J (X ω)) ω ∂μ) = 0 at hh
  rw [hab, integral_sub' ((integrable_const _).indicator hE) hi, sub_eq_zero,
    integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
    hl.integral_comp hg.aestronglyMeasurable] at hh
  exact hh.trans (tilt (v := ⟨u,hu.le⟩) (ne_of_gt hu) a z hJ)

theorem continuous_balance {x : ℝ} (a : ℝ)
    (hr : ∀ᶠ y in 𝓝 x, y ∈ J ↔ x ∈ J)
    (hl : ∀ᶠ y in 𝓝 x, -y ∈ J ↔ -x ∈ J) : ContinuousAt (balance a J) x := by
  have h : ContinuousAt (fun y => (if -x ∈ J then (1:ℝ) else 0) -
      (if x ∈ J then Real.exp (2*a*y) else 0)) x := by
    by_cases hx : x ∈ J <;> simp only [hx, ↓reduceIte] <;> fun_prop
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hr,hl] with y hyr hyl
  simp only [balance, Set.indicator, hyr, hyl]

theorem compare_near {x y b : ℝ} {F : ℝ → ℝ} (hc : ContinuousAt F y)
    (hx : F y = x) (h : x ≠ b) :
    ∀ᶠ r in 𝓝 y, b < F r ↔ b < x := by
  rcases h.lt_or_gt with hl | hl
  · filter_upwards [hc.eventually (gt_mem_nhds (hx ▸ hl : F y < b))] with r hr
    exact iff_of_false (not_lt.mpr hr.le) (not_lt.mpr hl.le)
  · filter_upwards [hc.eventually (lt_mem_nhds (hx ▸ hl : b < F y))] with r hr
    exact iff_of_true hr hl

end Wiener
end Entrance
