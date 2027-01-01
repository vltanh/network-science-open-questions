module

public import Entrance.BrownianShift

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

theorem base_meas (h : DriverLaw μ B T c) (t : ℝ) (hu : 0 ≤ u) :
    Measurable (peak (basePath B t) u) := by
  apply measurable_peak hu (fun ω => bounded_base h ω t u)
  · intro w _
    have := h.measurableB
    unfold basePath
    fun_prop
  · intro ω _ _
    have := h.continuousB ω
    unfold basePath
    fun_prop

theorem base_at (h : DriverLaw μ B T c) (t : ℝ) (hu : 0 < u) (ω : Ω) :
    ContinuousAt (fun w => peak (basePath B t) w ω) u := by
  let X := basePath B t ω
  have hx : Continuous X := by
    have := h.continuousB ω
    unfold X basePath
    fun_prop
  have hc : Continuous (fun v : ℝ =>
      sSup ((fun s => X (v*s)) '' Set.Icc (0:ℝ) 1)) := by
    apply isCompact_Icc.continuous_sSup (f := fun v s => X (v*s))
    exact hx.comp (continuous_fst.mul continuous_snd)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with w hw
  have he := Set.image_mul_left_Icc hw.le (zero_le_one : (0:ℝ) ≤ 1)
  rw [mul_zero, mul_one] at he
  change sSup (X '' Set.Icc 0 w) = sSup ((X ∘ (fun r => w*r)) '' Set.Icc 0 1)
  rw [Set.image_comp, he]

theorem base_continuity [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {s : ℝ} (hs : 0 < s) (t : ℝ) (hu : 0 < u) :
    ContinuousAt (fun w => μ.real {ω | s ≤ peak (basePath B t) w ω}) u := by
  let A := fun w => {ω | s ≤ peak (basePath B t) w ω}
  have hm (w : ℝ) (hw : 0 < w) : MeasurableSet (A w) :=
    measurableSet_le measurable_const (base_meas h t hw.le)
  have ht : Tendsto (fun w => ∫ ω, (A w).indicator (fun _ => (1:ℝ)) ω ∂μ) (𝓝 u)
      (𝓝 (∫ ω, (A u).indicator (fun _ => (1:ℝ)) ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [lt_mem_nhds hu] with w hw
      exact (measurable_const.indicator (hm _ hw)).aestronglyMeasurable
    · refine Eventually.of_forall fun w => Eventually.of_forall fun ω => ?_
      by_cases hx : ω ∈ A w <;> simp [Set.indicator, hx]
    · filter_upwards [avoids_level h hs t hu] with ω hω
      refine tendsto_const_nhds.congr' ?_
      rcases hω.lt_or_gt with h₁ | h₁
      · filter_upwards [(base_at h t hu ω).eventually (gt_mem_nhds h₁)] with w hw
        simp [Set.indicator,A,not_le.mpr h₁,not_le.mpr hw]
      · filter_upwards [(base_at h t hu ω).eventually (lt_mem_nhds h₁)] with w hw
        simp [Set.indicator,A,h₁.le,hw.le]
  rw [integral_indicator (hm u hu), setIntegral_const, smul_eq_mul, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [lt_mem_nhds hu] with w hw
  simp only [integral_indicator (hm w hw), setIntegral_const, smul_eq_mul, mul_one]
  rfl

theorem line_sandwich (h : DriverLaw μ B T c) (a : ℝ) (hu : 0 ≤ u) (ω : Ω) :
    peak (line B a) u ω ≤ peak (basePath B a) u ω ∧
    peak (basePath B a) u ω ≤ peak (line B a) u ω + u^2 / 2 := by
  have he := Set.nonempty_Icc.mpr hu
  constructor
  · refine csSup_le (he.image _) ?_
    rintro _ ⟨w,hw,rfl⟩
    refine le_trans ?_ (le_csSup (bounded_base h ω a u) ⟨w,hw,rfl⟩)
    unfold line basePath
    nlinarith [sq_nonneg w]
  · refine csSup_le (he.image _) ?_
    rintro _ ⟨w,hw,rfl⟩
    have hl : line B a ω w ≤ peak (line B a) u ω :=
      le_csSup (line_bound h a ω u) ⟨w,hw,rfl⟩
    unfold line at hl
    unfold basePath line
    nlinarith [hw.1,hw.2]

theorem reflection [IsProbabilityMeasure μ] (h : DriverLaw μ B T c)
    {s : ℝ} (hs : 0 < s) (a δ : ℝ) :
    ReflectionBounds s a δ (fun u => μ.real {ω | s+δ*u < peak (basePath B a) u ω}) ∧
    ReflectionBounds s a δ (fun u => μ.real {ω | s+δ*u ≤ peak (basePath B a) u ω}) := by
  have hc : Continuous (fun w : ℝ => s + δ*w - w^2/2) := by fun_prop
  have he := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (lt_mem_nhds (by simpa using hs : 0 < s+δ*0-(0:ℝ)^2/2))
  have ht : ∀ᶠ w : ℝ in 𝓝[>] 0,
      reflected a (s+δ*w) w ≤ μ.real {ω | s+δ*w < peak (basePath B a) w ω} ∧
      μ.real {ω | s+δ*w ≤ peak (basePath B a) w ω} ≤ reflected a (s+δ*w-w^2/2) w := by
    filter_upwards [self_mem_nhdsWithin, he] with w hw hp
    change 0 < s + δ*w - w^2/2 at hp
    have hz : 0 < s+δ*w := by nlinarith [sq_nonneg w]
    rw [← line_strict h a hw hz, ← line_closed h a hw hp]
    constructor
    · exact measureReal_mono fun ω hω => lt_of_lt_of_le hω (line_sandwich h a (le_of_lt hw) ω).1
    · refine measureReal_mono ?_
      intro ω hω
      exact sub_le_iff_le_add.mpr (le_trans hω (line_sandwich h a (le_of_lt hw) ω).2)
  have hm (w : ℝ) : μ.real {ω | s+δ*w < peak (basePath B a) w ω} ≤
      μ.real {ω | s+δ*w ≤ peak (basePath B a) w ω} :=
    measureReal_mono fun ω hw => (show s+δ*w < peak (basePath B a) w ω from hw).le
  exact ⟨ht.mono (fun w hw => ⟨hw.1,(hm w).trans hw.2⟩),
    ht.mono (fun w hw => ⟨hw.1.trans (hm w), hw.2⟩)⟩

end Wiener
end Entrance
