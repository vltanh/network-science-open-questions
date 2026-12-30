module

public import MayerRatios.ThresholdArcEnds

@[expose] public section

namespace MayerRatios.Threshold.Curve

open Filter Topology MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

variable {u : ℝ → ℝ} {y : ℝ}

def value (a : ℝ) (τ : Measure ℝ) (u : ℝ → ℝ) (y : ℝ) :=
  if y < Real.pi / a then Real.exp (height a τ u y) else 0

theorem value_last (a : ℝ) (τ : Measure ℝ) (u : ℝ → ℝ) : value a τ u (Real.pi / a) = 0 :=
  ite_eq_right (lt_irrefl _)

theorem value_pos (hy : y < Real.pi / a) : 0 < value a τ u y := by
  rw [value, ite_eq_left hy]
  exact Real.exp_pos _

theorem value_local (τ : Measure ℝ) (u : ℝ → ℝ) (hy : y < Real.pi / a) :
    value a τ u =ᶠ[𝓝 y] fun z => Real.exp (height a τ u z) := by
  filter_upwards [gt_mem_nhds hy] with z hz
  exact ite_eq_left hz

theorem path_slit (h₀ : 0 < u 0) (hy : 0 ≤ y) : pt (u y) y ∈ slitPlane := by
  rcases hy.eq_or_lt with hy' | hy'
  · subst y
    exact Or.inl (by simpa)
  exact on_slit (by simpa)

theorem value_eq (ht : Thresholds a τ) (h₀ : 0 < u 0)
    (hu : ∀ y ∈ Set.Ico 0 (Real.pi / a), angle a τ (u y) y = 0)
    (hy : y ∈ Set.Ico 0 (Real.pi / a)) :
    F τ (pt (u y) y) = value a τ u y * pt (u y) y := by
  have hs := slitPlane_ne_zero (path_slit h₀ hy.1)
  have e : ((height a τ u y):ℂ) = LogQ a τ (pt (u y) y) := by
    apply Complex.ext
    · rfl
    · exact (hu y hy).symm
  rw [value, ite_eq_left hy.2, ofReal_exp, e, exp_LogQ ht (by simpa) hs, div_mul_cancel₀ _ hs]

theorem value_cont (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    (h₀ : 0 < u 0) (hc : ContinuousOn u (Set.Ico 0 (Real.pi / a)))
    (hy : y ∈ Set.Ico 0 (Real.pi / a)) :
    ContinuousWithinAt (value a τ u) (Set.Icc 0 (Real.pi / a)) y := by
  have hh := value_local τ u hy.2
  apply ContinuousWithinAt.congr_of_eventuallyEq _ (hh.filter_mono nhdsWithin_le_nhds)
    hh.self_of_nhds
  have hcy : ContinuousWithinAt u (Set.Icc 0 (Real.pi / a)) y := by
    apply (hc y hy).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_eventually.mpr
    filter_upwards [gt_mem_nhds hy.2] with z hz hz'
    exact ⟨hz'.1, hz⟩
  have hyp : ContinuousWithinAt (fun z => pt (u z) z) (Set.Icc 0 (Real.pi / a)) y := by
    unfold pt
    fun_prop
  have hq := (log_deriv ht hd (path_slit h₀ hy.1) (by simpa)).continuousAt
  exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
    (continuous_re.continuousAt.comp_continuousWithinAt (hq.comp_continuousWithinAt (f := fun z => pt (u z) z) hyp))

theorem bound_transform (ht : Thresholds a τ) {s : ℂ} (hs : s.re ≤ 0) :
    ‖F τ s‖ ≤ 1 := by
  let := ht.law
  have h : ∀ᵐ t : ℝ ∂τ, ‖exp ((t:ℂ)*s)‖ ≤ 1 := by
    filter_upwards [ht.bounds] with t ht'
    rw [norm_exp, Real.exp_le_one_iff, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (ht.pos.le.trans ht'.1) hs
  simpa [F] using norm_integral_le_of_norm_le_const h

theorem value_endpoint (ht : Thresholds a τ) (h₀ : 0 < u 0)
    (hu : ∀ y ∈ Set.Ico 0 (Real.pi / a), angle a τ (u y) y = 0)
    (he : Tendsto u (𝓝[<] (Real.pi / a)) atBot) :
    ContinuousWithinAt (value a τ u) (Set.Icc 0 (Real.pi / a)) (Real.pi / a) := by
  apply ContinuousWithinAt.mono _ Set.Icc_subset_Iic_self
  apply continuousWithinAt_Iio_iff_Iic.mp
  rw [ContinuousWithinAt, value_last]
  apply tendsto_order.mpr
  have hp := div_pos Real.pi_pos ht.pos
  constructor
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT hp] with y hy
    exact hb.trans (value_pos hy.2)
  intro b hb
  filter_upwards [Ioo_mem_nhdsLT hp, he.eventually (eventually_lt_atBot (-(1/b)))]
    with y hy hby
  have h₁ := value_pos (τ := τ) (u := u) hy.2
  let s := pt (u y) y
  have hs : s.re < -(1/b) := by simpa [s] using hby
  have hs₀ : s.re ≤ 0 := hs.le.trans (neg_nonpos.mpr (by positivity))
  have hs₁ : 1/b < ‖s‖ :=
    (lt_neg.mpr hs).trans_le ((neg_le_abs s.re).trans (abs_re_le_norm s))
  have h := bound_transform ht hs₀
  rw [show F τ s = _ from value_eq ht h₀ hu (Set.Ioo_subset_Ico_self hy),
    norm_mul, Complex.norm_of_nonneg h₁.le] at h
  have hm := (mul_lt_mul_of_pos_left hs₁ h₁).trans_le h
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ hb, one_mul] at hm
  exact hm

theorem value_anti (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    (hu : ∀ y ∈ Set.Ioo 0 (Real.pi / a), angle a τ (u y) y = 0)
    (hc : ContinuousOn (value a τ u) (Set.Icc 0 (Real.pi / a))) :
    StrictAntiOn (value a τ u) (Set.Icc 0 (Real.pi / a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  intro z hz
  rw [interior_Icc] at hz
  obtain ⟨d, hd', h⟩ := (interior_arc ht hd hu hz).2
  rw [(h.exp.congr_of_eventuallyEq (value_local τ u hz.2)).deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hd'

end
end MayerRatios.Threshold.Curve
