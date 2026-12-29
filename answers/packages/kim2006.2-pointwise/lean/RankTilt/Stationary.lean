module

public import RankTilt.Series
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

/-- Slope of the tilted mean. -/
def meanSlope (z : ℝ) : ℝ :=
  1 - z * series 1 z ^ 2 / series 0 z ^ 2

theorem meanSlope_pos {z : ℝ} (hz : 0 ≤ z) : 0 < meanSlope z := by
  have h := series_pos 0 hz
  exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos h)).mpr (first_square hz))

theorem meanDerivative {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt degreeMean (meanSlope z) z := by
  have hp := (series_pos 0 hz).ne'
  have h := (((hasDerivAt_id' z).mul (seriesDerivative 1 z)).div (seriesDerivative 0 z) hp)
  convert h using 1
  · rfl
  · change meanSlope z = ((1 * series 1 z + z * series 2 z) * series 0 z -
      z * series 1 z * series 1 z) / series 0 z ^ 2
    rw [one_mul, ← series_recurrence]
    unfold meanSlope
    field_simp

theorem meanContinuous : ContinuousOn degreeMean (Set.Ici 0) :=
  continuousOn_of_forall_continuousAt (fun _ hx => (meanDerivative hx).continuousAt)

theorem meanIncreasing : StrictMonoOn degreeMean (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) meanContinuous
  rw [interior_Ici]
  intro z hz
  have h : 0 < z := hz
  rw [(meanDerivative h.le).deriv]
  exact meanSlope_pos h.le

theorem meanSurjective {θ : ℝ} (h : 0 < θ) : ∃ z : ℝ, 0 < z ∧ degreeMean z = θ := by
  let t := θ*(θ+1)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hp, -, hu⟩ := degreeMeanBounds _ ht
  have hb : θ ≤ degreeMean t := by
    by_contra! hθ
    unfold t at hu
    nlinarith
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc ht.le
    (meanContinuous.mono Set.Icc_subset_Ici_self) (show θ ∈ Set.Icc (degreeMean 0)
      (degreeMean t) from ⟨by simpa using h.le, hb⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 (fun e => ?_), hx'⟩
  rw [← e, degreeMean_zero] at hx'
  exact h.ne hx'

theorem logDerivative {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (fun t => Real.log (series 0 t)) (series 1 z / series 0 z) z :=
  (seriesDerivative 0 z).log (series_pos _ hz).ne'

private theorem logLinear : StrictAntiOn (fun t => Real.log (series 0 t) - t) (Set.Ici 0) := by
  have h : ∀ z : ℝ, 0 ≤ z →
      HasDerivAt (fun t => Real.log (series 0 t) - t) (series 1 z / series 0 z - 1) z :=
    fun z hz => (logDerivative hz).sub (hasDerivAt_id' z)
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuousOn_of_forall_continuousAt (fun z hz => (h z hz).continuousAt))
  rw [interior_Ici]
  intro z hz
  have hp : 0 < z := hz
  rw [(h z hp.le).deriv]
  apply sub_neg.mpr
  rw [div_lt_one (series_pos 0 hp.le), series_recurrence]
  exact lt_add_of_pos_right _ (mul_pos hp (series_pos _ hp.le))

private theorem logQuadratic :
    StrictAntiOn (fun t : ℝ => Real.log (series 0 (t^2)) - 2*t) (Set.Ici 0) := by
  have h (z : ℝ) : HasDerivAt (fun t => Real.log (series 0 (t^2)) - 2*t)
      ((series 1 (z^2) / series 0 (z^2)) * (2*z) - 2) z := by
    have hp : HasDerivAt (fun t => t^2) (2*z) z := by simpa using hasDerivAt_pow 2 z
    simpa only [mul_one, Function.comp_def, Pi.sub_def] using ((logDerivative (sq_nonneg z)).comp (h := fun t => t^2) z hp).sub
      ((hasDerivAt_id' z).const_mul 2)
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuousOn_of_forall_continuousAt (fun z _ => (h z).continuousAt))
  rw [interior_Ici]
  intro z hz
  have hp : 0 < z := hz
  rw [(h z).deriv]
  have hb : degreeMean (z^2) < z := by
    nlinarith only [(degreeMeanBounds _ (sq_pos_of_pos hp)).2.1, hp]
  unfold degreeMean at hb
  rw [mul_div_assoc] at hb
  apply neg_of_mul_neg_right _ hp.le
  linarith only [hb]

/-- An upper envelope for the degree generating function. -/
theorem seriesBounds (z : ℝ) (hz : 0 ≤ z) :
    1 ≤ series 0 z ∧ Real.log (series 0 z) ≤ min z (2 * Real.sqrt z) := by
  refine ⟨series_one_le hz, le_min ?_ ?_⟩
  · have h := logLinear.antitoneOn (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show z ∈ Set.Ici 0 from hz) hz
    simpa [series_zero] using h
  · have hp := Real.sqrt_nonneg z
    have h := logQuadratic.antitoneOn (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)
      (show Real.sqrt z ∈ Set.Ici 0 from hp) hp
    simpa [series_zero, Real.sq_sqrt hz] using h

/-- Stationary equation for the diagonal variational problem. -/
def score (z : ℝ) : ℝ := 3 * degreeMean z - 2 * Real.log (series 0 z)

/-- Derivative of the score multiplied by the positive series squared. -/
def curvature (z : ℝ) : ℝ :=
  3 * series 0 z ^ 2 - 3 * z * series 1 z ^ 2 - 2 * series 0 z * series 1 z

theorem scoreDerivative {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt score (curvature z / series 0 z ^ 2) z := by
  have hp := series_pos 0 hz
  convert ((meanDerivative hz).const_mul 3).sub ((logDerivative hz).const_mul 2) using 1
  · rfl
  · unfold meanSlope curvature
    field_simp

theorem curvatureDerivative (z : ℝ) :
    HasDerivAt curvature (series 1 z ^ 2 - 2 * series 0 z * series 2 z) z := by
  have a := seriesDerivative 0 z
  have b := seriesDerivative 1 z
  have h := (((a.pow 2).const_mul 3).sub (((hasDerivAt_id' z).const_mul 3).mul
    (b.pow 2))).sub ((a.const_mul 2).mul b)
  convert h using 1
  · rfl
  · simp only [show (0:ℕ)+1 = 1 by rfl, show (1:ℕ)+1 = 2 by rfl,
      show (2:ℕ)-1 = 1 by rfl, pow_one, Nat.cast_ofNat, mul_one, Pi.pow_apply]
    rw [series_recurrence]
    ring

theorem curvatureDecreasing : StrictAntiOn curvature (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuousOn_of_forall_continuousAt (fun z _ => (curvatureDerivative z).continuousAt))
  rw [interior_Ici]
  intro z hz
  rw [(curvatureDerivative z).deriv]
  exact sub_neg.mpr (third_square hz)

theorem scoreContinuous : ContinuousOn score (Set.Ici 0) :=
  continuousOn_of_forall_continuousAt (fun _ hx => (scoreDerivative hx).continuousAt)

@[simp] theorem score_zero : score 0 = 0 := by simp [score, series_zero]

@[simp] theorem curvature_zero : curvature 0 = 1 := by
  norm_num [curvature, series_zero]

theorem score_neg36 : score 36 < 0 := by
  have h : Real.exp 9 < 9000 := by
    have h1 : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
    have h9 := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by decide : (9:ℕ) ≠ 0)
    rw [← Real.exp_natCast_mul] at h9
    norm_num at h9
    linarith
  have hlog := (Real.lt_log_iff_exp_lt (series_pos 0 (show (0:ℝ) ≤ 36 by norm_num))).mpr
    (h.trans series_lower36)
  have hm := (degreeMeanBounds 36 (by norm_num)).2.1
  unfold score
  nlinarith only [hlog, hm]

private theorem exists_curvature_zero :
    ∃ p : ℝ, 0 < p ∧ p < 36 ∧ curvature p = 0 := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope score (fun z => curvature z / series 0 z ^ 2)
    (show (0:ℝ) < 36 by norm_num) (scoreContinuous.mono Set.Icc_subset_Ici_self)
    (fun _ hx => scoreDerivative hx.1.le)
  have hneg : curvature x < 0 := by
    by_contra! hc
    have hp := div_nonneg hc (sq_nonneg (series 0 x))
    rw [h, score_zero] at hp
    linarith [score_neg36]
  have hcon : ContinuousOn curvature (Set.Icc 0 x) :=
    continuousOn_of_forall_continuousAt (fun z _ => (curvatureDerivative z).continuousAt)
  obtain ⟨p, hp, hp'⟩ := intermediate_value_Icc' hx.1.le hcon
    (show (0:ℝ) ∈ Set.Icc (curvature x) (curvature 0) from ⟨hneg.le, by simp⟩)
  refine ⟨p, lt_of_le_of_ne hp.1 ?_, hp.2.trans_lt hx.2, hp'⟩
  intro h0
  rw [← h0, curvature_zero] at hp'
  exact one_ne_zero hp'

private theorem scorePeak :
    ∃ p : ℝ, 0 < p ∧ p < 36 ∧ StrictMonoOn score (Set.Icc 0 p) ∧
      StrictAntiOn score (Set.Ici p) := by
  obtain ⟨p, hp, hp', hz⟩ := exists_curvature_zero
  refine ⟨p, hp, hp', ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 p)
      (scoreContinuous.mono Set.Icc_subset_Ici_self)
    rw [interior_Icc]
    intro z hz'
    have ht := curvatureDecreasing hz'.1.le hp.le hz'.2
    rw [hz] at ht
    rw [(scoreDerivative hz'.1.le).deriv]
    exact div_pos ht (sq_pos_of_pos (series_pos _ hz'.1.le))
  · apply strictAntiOn_of_deriv_neg (convex_Ici p)
      (scoreContinuous.mono (Set.Ici_subset_Ici.mpr hp.le))
    rw [interior_Ici]
    intro z hz'
    have hz0 : 0 < z := hp.trans hz'
    have ht := curvatureDecreasing hp.le hz0.le hz'
    rw [hz] at ht
    rw [(scoreDerivative hz0.le).deriv]
    exact div_neg_of_neg_of_pos ht (sq_pos_of_pos (series_pos _ hz0.le))

private theorem score_sign {u : ℝ} (hu : 0 < u) (h : score u = 0) :
    (∀ z : ℝ, 0 < z → z < u → 0 < score z) ∧ (∀ z : ℝ, u < z → score z < 0) := by
  obtain ⟨p, hp, -, h₁, h₂⟩ := scorePeak
  have hpos (x : ℝ) (hx : 0 < x) (hxp : x ≤ p) : 0 < score x := by
    have hlt := h₁ (Set.left_mem_Icc.mpr hp.le) ⟨hx.le, hxp⟩ hx
    simpa using hlt
  have hpu : p < u := lt_of_not_ge (fun hle => (hpos u hu hle).ne h.symm)
  constructor
  · intro z hz hzu
    rcases le_total z p with hle | hle
    · exact hpos z hz hle
    · exact h ▸ h₂ hle hpu.le hzu
  · intro z huz
    exact h ▸ h₂ hpu.le (hpu.trans huz).le huz

theorem score_sign_of_root {u : ℝ} (hu : 0 < u)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    (∀ z : ℝ, 0 < z → z < u → 0 < score z) ∧ (∀ z : ℝ, u < z → score z < 0) :=
  score_sign hu (sub_eq_zero.mpr h)

/-- Existence and uniqueness of the positive root. -/
theorem criticalPoint :
    ∃! z : ℝ, 0 < z ∧ 3 * degreeMean z = 2 * Real.log (series 0 z) := by
  obtain ⟨p, hp, hp', h₁, -⟩ := scorePeak
  have hpos := h₁ (Set.left_mem_Icc.mpr hp.le) (Set.right_mem_Icc.mpr hp.le) hp
  rw [score_zero] at hpos
  obtain ⟨u, hu, h⟩ := intermediate_value_Icc' hp'.le
    (scoreContinuous.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hp.le)))
    (show (0:ℝ) ∈ Set.Icc (score 36) (score p) from ⟨score_neg36.le, hpos.le⟩)
  have hu' := hp.trans_le hu.1
  refine ⟨u, ⟨hu', sub_eq_zero.mp h⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  have he : score z = 0 := sub_eq_zero.mpr hz'
  rcases lt_trichotomy z u with hzu | hzu | hzu
  · exact ((score_sign hu' h).1 z hz hzu).ne' he |>.elim
  · exact hzu
  · exact ((score_sign hu' h).2 z hzu).ne he |>.elim

end RankTilt
