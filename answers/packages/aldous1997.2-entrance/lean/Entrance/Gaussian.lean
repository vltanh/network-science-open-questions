module

public import Entrance.OneLevel
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian tail bounds and the coefficients in the reflection formula. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

private def g (x : ℝ) := Real.exp (-(1/2:ℝ)*x^2)
private def d := (Real.sqrt (2 * Real.pi))⁻¹
private def area (x : ℝ) := ∫ y in Set.Ioi x, g y

private theorem g_pos (x : ℝ) : 0 < g x := Real.exp_pos _
private theorem d_pos : 0 < d := by unfold d; positivity
private theorem g_int : Integrable g volume :=
  integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
private theorem first_int : Integrable (fun y => y*g y) volume :=
  integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)

private theorem tail_deriv (x : ℝ) : HasDerivAt normalTail (d * -g x) x := by
  have h : Continuous g := by unfold g; fun_prop
  have he : normalTail = fun y => d * ((∫ z in y..0, g z) + area 0) := by
    funext y
    rw [← intervalIntegral.integral_Ioi_sub_Ioi'
      (g_int.integrableOn (s := Set.Ioi y)) (g_int.integrableOn (s := Set.Ioi 0))]
    unfold area
    rw [sub_add_cancel]
    rfl
  rw [he]
  have ht := intervalIntegral.integral_hasDerivAt_left
    (g_int.intervalIntegrable (a := x) (b := 0))
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact (ht.add_const (area 0)).const_mul d

private theorem tail_mem (x : ℝ) : normalTail x ∈ Set.Icc (0:ℝ) 1 := by
  change d * area x ∈ Set.Icc (0:ℝ) 1
  refine ⟨mul_nonneg d_pos.le (setIntegral_nonneg measurableSet_Ioi
    (fun y _ => (g_pos y).le)),?_⟩
  have ha : area x ≤ ∫ y, g y :=
    setIntegral_le_integral g_int (Eventually.of_forall fun y => (g_pos y).le)
  have he : (∫ y, g y) = Real.sqrt (2 * Real.pi) := by
    unfold g
    rw [integral_gaussian,show Real.pi / (1/2) = 2*Real.pi by ring]
  rw [he] at ha
  exact (mul_le_mul_of_nonneg_left ha d_pos.le).trans_eq
    (inv_mul_cancel₀ (by positivity))

/-- The rescaled Gaussian tail is decreasing and convex on nonnegative levels. See `lem:normal-shape`. -/
theorem normalTailShape (u : ℝ) (hu : 0 < u) :
    Antitone (fun z => normalTail (z / Real.sqrt u)) ∧
    Continuous (fun z => normalTail (z / Real.sqrt u)) ∧
    ConvexOn ℝ (Set.Ici 0) (fun z => normalTail (z / Real.sqrt u)) ∧
    ∀ z, normalTail (z / Real.sqrt u) ∈ Set.Icc (0:ℝ) 1 := by
  let F := fun z => normalTail (z / Real.sqrt u)
  have hd (z : ℝ) : HasDerivAt F (d * -g (z / Real.sqrt u) * (1 / Real.sqrt u)) z :=
    (tail_deriv _).comp z ((hasDerivAt_id' z).div_const _)
  have hf : Differentiable ℝ F := fun z => (hd z).differentiableAt
  refine ⟨antitone_of_deriv_nonpos hf ?_,hf.continuous,
    MonotoneOn.convexOn_of_deriv (convex_Ici _) hf.continuous.continuousOn
      hf.differentiableOn ?_,fun _ => tail_mem _⟩
  · intro z
    rw [(hd z).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos d_pos.le (neg_nonpos.mpr (g_pos _).le))
      (by positivity)
  · intro x hx y _ hxy
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hd x).deriv,(hd y).deriv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ d_pos.le
    apply neg_le_neg
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hxy (by positivity)) 2)
      (by norm_num)

private theorem first_area (x : ℝ) : (∫ y in Set.Ioi x, y*g y) = g x := by
  have hd (y : ℝ) : HasDerivAt (fun z => -g z) (y * g y) y := by
    have h := ((((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul
      (-(1/2:ℝ))).exp).neg
    unfold g
    simp only [sq]
    convert h using 1
    simp only [Pi.mul_apply]
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (α := ℝ) (show (2:ℕ) ≠ 0 by decide)).const_mul_atTop
      (by norm_num : (0:ℝ) < 1/2)
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr
    intro y
    simp [g]
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun z => -g z)
    (f' := fun y => y*g y) (a := x) (fun y _ => hd y) first_int.integrableOn hlim.neg
  simpa using he

private theorem area_bounds {x : ℝ} (hx : 0 < x) :
    x * area x ≤ g x ∧ g x - g (x+1) ≤ (x+1)*area x := by
  constructor
  · rw [← first_area,area,← integral_const_mul]
    exact setIntegral_mono_on (g_int.const_mul _).integrableOn first_int.integrableOn
      measurableSet_Ioi (fun y hy => mul_le_mul_of_nonneg_right
        (Set.mem_Ioi.mp hy).le (g_pos y).le)
  · have hl := intervalIntegral.integral_mono_on (show x ≤ x+1 by linarith)
      first_int.intervalIntegrable (g_int.const_mul (x+1)).intervalIntegrable
      (fun y hy => mul_le_mul_of_nonneg_right hy.2 (g_pos y).le)
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_Ioi_sub_Ioi' first_int.integrableOn first_int.integrableOn,
      first_area,first_area,
      ← intervalIntegral.integral_Ioi_sub_Ioi' g_int.integrableOn g_int.integrableOn] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (setIntegral_nonneg measurableSet_Ioi fun _ _ => (g_pos _).le))
      (by positivity))

private theorem normalized_area {x : ℝ} (hx : 0 < x) :
    x/(x+1) * (1 - Real.exp (-(x+1/2))) ≤ x*area x * Real.exp (x^2/2) ∧
    x*area x * Real.exp (x^2/2) ≤ 1 := by
  have h1 : g x * Real.exp (x^2/2) = 1 := by
    rw [g,← Real.exp_add,show -(1/2:ℝ)*x^2 + x^2/2 = 0 by ring,Real.exp_zero]
  have h2 : g (x+1) * Real.exp (x^2/2) = Real.exp (-(x+1/2)) := by
    rw [g,← Real.exp_add]
    congr 1
    ring
  constructor
  · have he : 1 - Real.exp (-(x+1/2)) = (g x - g (x+1)) * Real.exp (x^2/2) := by
      rw [sub_mul,h1,h2]
    rw [he]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (area_bounds hx).2 (Real.exp_pos _).le) (by positivity)) ?_
    exact le_of_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_right (area_bounds hx).1 (Real.exp_pos _).le).trans_eq h1

/-- Gaussian tail asymptotics from integration on a half-line. See `lem:normal-tail`. -/
theorem millsLimit :
    Tendsto (fun x => x * normalTail x * Real.exp (x^2/2)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi))⁻¹) := by
  have ha : Tendsto (fun x : ℝ => x/(x+1)) atTop (𝓝 1) := by
    have ht : Tendsto (fun x : ℝ => x+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_id
    have h := ((tendsto_const_nhds (x := 1)).div_atTop ht).const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have hb : Tendsto (fun x : ℝ => Real.exp (-(x+1/2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (1/2) tendsto_id)
  have hl := ha.mul (hb.const_sub 1)
  rw [sub_zero,mul_one] at hl
  have h : Tendsto (fun x => x*area x*Real.exp (x^2/2)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun _ hx => (normalized_area hx).1)
      ((eventually_gt_atTop 0).mono fun _ hx => (normalized_area hx).2)
  have ht := h.const_mul d
  rw [mul_one] at ht
  apply ht.congr
  intro x
  change d * (x*area x*Real.exp (x^2/2)) = x * (d*area x) * Real.exp (x^2/2)
  ring

private theorem level_limit (s v b : ℝ) :
    Tendsto (fun u => s+v*u+b*u^2) (𝓝[>] 0) (𝓝 s) := by
  simpa using ((atZero.const_mul v).const_add s).add ((atZero.pow 2).const_mul b)

/-- Linear shifts of the Gaussian level contribute a constant factor. See `lem:normal-shift`. -/
theorem normalShift (s v b : ℝ) (hs : 0 < s) :
    normalizes (fun u => normalTail ((s+v*u+b*u^2)/Real.sqrt u)) (s^2)
      ((Real.sqrt (2 * Real.pi))⁻¹ / s * Real.exp (-(s*v))) := by
  let h (u : ℝ) := s+v*u+b*u^2
  let z (u : ℝ) := h u / Real.sqrt u
  let E (u : ℝ) := -(v+b*u) * (2*s + (v+b*u)*u) / 2
  have hh : Tendsto h (𝓝[>] 0) (𝓝 s) := level_limit s v b
  have hroot : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using atZero.sqrt,positiveTime.mono fun _ hu => Real.sqrt_pos.mpr hu⟩
  have hz : Tendsto z (𝓝[>] 0) atTop := by
    simp only [z,div_eq_mul_inv]
    exact hh.pos_mul_atTop hs (tendsto_inv_nhdsGT_zero.comp hroot)
  have hE : Tendsto E (𝓝[>] 0) (𝓝 (-(s*v))) := by
    have he : Continuous E := by unfold E; fun_prop
    have h0 : E 0 = -(s*v) := by unfold E; ring
    rw [← h0]
    exact he.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  unfold normalizes
  apply (((millsLimit.comp hz).div hh hs.ne').mul hE.rexp).congr'
  filter_upwards [positiveTime,hh.eventually_const_lt hs] with u hu hhu
  have hφ : (z u)^2/2 + E u = -(-s^2/(2*u)) := by
    unfold z E
    rw [div_pow,Real.sq_sqrt hu.le]
    unfold h
    field_simp
    ring
  change z u * normalTail (z u) * Real.exp (z u ^ 2/2) / h u * Real.exp (E u) =
    normalTail (z u) / gaussianScale (s^2) u
  rw [gaussianScale,div_mul_eq_mul_div,mul_assoc,← Real.exp_add,hφ,Real.exp_neg]
  have hru := Real.sqrt_pos.mpr hu
  unfold z
  field_simp

private theorem reflected_shift (s a δ b : ℝ) (hs : 0 < s) :
    normalizes (fun u => reflected a (s+δ*u+b*u^2) u) (s^2)
      (2*(d / s) * Real.exp (-(s*(a+δ)))) := by
  have hl := normalShift s (δ+a) b hs
  have hr := normalShift s (δ-a) b hs
  have hw := ((level_limit s δ b).const_mul (2*a)).neg.rexp
  unfold normalizes at hl hr ⊢
  have he : Real.exp (-(2*a*s)) * Real.exp (-(s*(δ-a))) =
      Real.exp (-(s*(a+δ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have ht := hl.add (hw.mul hr)
  rw [show -(s*(δ+a)) = -(s*(a+δ)) by ring,
    mul_left_comm (Real.exp (-(2*a*s))) _ (Real.exp (-(s*(δ-a)))),he,
    ← two_mul,← mul_assoc] at ht
  apply ht.congr
  intro u
  dsimp only
  rw [reflected,show s+δ*u+b*u^2+a*u = s+(δ+a)*u+b*u^2 by ring,
    show s+δ*u+b*u^2-a*u = s+(δ-a)*u+b*u^2 by ring,
    ← mul_div_assoc (Real.exp _) _ (gaussianScale _ _),← add_div]

/-- Reflection at neighboring levels gives the quadratic-boundary coefficient. See `lem:reflection`. -/
theorem reflectionLimit (s a δ : ℝ) (F : ℝ → ℝ) (hs : 0 < s)
    (hF : ∀ᶠ u : ℝ in 𝓝[>] 0,
      reflected a (s+δ*u) u ≤ F u ∧ F u ≤ reflected a (s+δ*u-u^2/2) u) :
    normalizes F (s^2) (2*((Real.sqrt (2 * Real.pi))⁻¹ / s) * Real.exp (-(s*(a+δ)))) := by
  have hlo : normalizes (fun u => reflected a (s+δ*u) u) (s^2)
      (2*(d / s) * Real.exp (-(s*(a+δ)))) := by
    simpa using reflected_shift s a δ 0 hs
  have hhi : normalizes (fun u => reflected a (s+δ*u-u^2/2) u) (s^2)
      (2*(d / s) * Real.exp (-(s*(a+δ)))) := by
    have h : (fun u : ℝ => s+δ*u+(-1/2)*u^2) = fun u => s+δ*u-u^2/2 := by
      funext u
      ring
    simpa only [show ∀ u : ℝ, s+δ*u+(-1/2)*u^2 = s+δ*u-u^2/2 from congrFun h] using
      reflected_shift s a δ (-1/2) hs
  unfold normalizes at hlo hhi ⊢
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hF,positiveTime] with u h hu
    exact div_le_div_of_nonneg_right h.1 (gaussianScale_pos hu _).le
  · filter_upwards [hF,positiveTime] with u h hu
    exact div_le_div_of_nonneg_right h.2 (gaussianScale_pos hu _).le

/-- An independent residual vanishing in probability preserves the lower Gaussian rate. See `lem:gaussian-lower`. -/
theorem gaussianLower (s ε τ κ : ℝ) (η p : ℝ → ℝ) (hs : 0 < s)
    (hε : 0 < ε) (hk : 0 < κ) (hη : Tendsto η (𝓝[>] 0) (𝓝 1))
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0, η u *
      normalTail ((s+ε+τ*u-κ*u^2/2) / Real.sqrt (κ*u)) ≤ p u) :
    ∃ (g : ℝ → ℝ) (l : ℝ), 0 < l ∧ normalizes g ((s+ε)^2/κ) l ∧
      ∀ᶠ u in 𝓝[>] 0, g u ≤ p u := by
  let S := (s+ε) / Real.sqrt κ
  let v := τ / Real.sqrt κ
  let b := -κ / (2*Real.sqrt κ)
  have hk' := Real.sqrt_pos.mpr hk
  have hS : 0 < S := by unfold S; positivity
  have he : (s+ε)^2 / κ = S^2 := by
    unfold S
    rw [div_pow,Real.sq_sqrt hk.le]
  have hn := normalShift S v b hS
  unfold normalizes at hn
  have hl := hη.mul hn
  rw [one_mul] at hl
  refine ⟨_,(Real.sqrt (2 * Real.pi))⁻¹ / S * Real.exp (-(S*v)),by positivity,?_,h⟩
  rw [he]
  unfold normalizes
  apply hl.congr'
  filter_upwards [positiveTime] with u hu
  have he' : (S+v*u+b*u^2)/Real.sqrt u =
      (s+ε+τ*u-κ*u^2/2) / Real.sqrt (κ*u) := by
    rw [Real.sqrt_mul hk.le]
    unfold S v b
    have := Real.sqrt_pos.mpr hu
    field_simp
    ring
  rw [he',← mul_div_assoc (η u) _ (gaussianScale _ _)]

end Entrance
