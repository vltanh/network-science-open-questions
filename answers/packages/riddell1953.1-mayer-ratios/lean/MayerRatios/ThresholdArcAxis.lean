module

public import MayerRatios.ThresholdArcInverse

@[expose] public section

namespace MayerRatios.Threshold.Curve

open Filter Topology MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

theorem axis (ht : Thresholds a τ) (x : ℝ) :
    0 < (F τ x).re ∧ (F τ x).im = 0 := by
  constructor
  · rw [F, integrate_re ht (by fun_prop)]
    apply positive_integral ht (by fun_prop)
    filter_upwards with t
    simp [exp_re, mul_re, mul_im, Real.exp_pos]
  · rw [F, integrate_im ht (by fun_prop)]
    simp [exp_im, mul_im]

def balance (τ : Measure ℝ) (x : ℝ) := x * (dF τ x).re - (F τ x).re

theorem balance_eq (ht : Thresholds a τ) (x : ℝ) :
    balance τ x = ∫ t, (t*x - 1)*Real.exp (t*x) ∂τ := by
  rw [balance, F, dF, integrate_re ht (by fun_prop), integrate_re ht (by fun_prop),
    ← integral_const_mul, ← integral_sub (finite_integral ht (by fun_prop))
      (finite_integral ht (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with t
  simp [mul_re, mul_im, exp_re]
  ring

theorem increasing_exp :
    StrictMonoOn (fun z : ℝ => (z-1)*Real.exp z) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
  intro z hz
  rw [interior_Ici, Set.mem_Ioi] at hz
  have hd := ((hasDerivAt_id' z).sub_const 1).mul (Real.hasDerivAt_exp z)
  change 0 < deriv ((fun x : ℝ => x - 1) * Real.exp) z
  rw [hd.deriv]
  nlinarith [mul_pos hz (Real.exp_pos z)]

theorem balance_increasing (ht : Thresholds a τ) :
    StrictMonoOn (balance τ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [balance_eq ht, balance_eq ht, ← sub_pos,
    ← integral_sub (finite_integral ht (by fun_prop)) (finite_integral ht (by fun_prop))]
  apply positive_integral ht (by fun_prop)
  filter_upwards [ht.bounds] with t ht'
  have ht₀ := ht.pos.trans_le ht'.1
  exact sub_pos.mpr (increasing_exp (mul_nonneg ht₀.le hx) (mul_nonneg ht₀.le hy)
    (mul_lt_mul_of_pos_left hxy ht₀))

theorem balance_root (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s) :
    ∃ x, 0 < x ∧ balance τ x = 0 := by
  have h : Differentiable ℂ (F τ) := fun s => (hd s).differentiableAt
  have hf : Continuous (F τ) := h.continuous
  have hf' : Continuous (dF τ) := by
    rw [show dF τ = deriv (F τ) from funext fun s => (hd s).deriv.symm]
    exact h.deriv.continuous
  have hc : Continuous (balance τ) := by unfold balance; fun_prop
  have h₀ : balance τ 0 < 0 := by simpa [balance] using (axis ht 0).1
  have ha := ht.pos
  have h₁ : 0 < balance τ (2/a) := by
    rw [balance_eq ht]
    apply positive_integral ht (by fun_prop)
    filter_upwards [ht.bounds] with t ht'
    apply mul_pos _ (Real.exp_pos _)
    rw [← mul_div_assoc, sub_pos, lt_div_iff₀ ha]
    linarith [ht'.1]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by positivity : 0 ≤ 2/a)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (balance τ 0) (balance τ (2/a)) from
      ⟨h₀.le, h₁.le⟩)
  exact ⟨x, lt_of_le_of_ne hx.1 (fun h' => h₀.ne (h'.symm ▸ he)), he⟩

theorem axis_angle (ht : Thresholds a τ) {x : ℝ} (hx : 0 < x) :
    angle a τ x 0 = 0 := by
  have hu : ((x:ℂ)).im ∈ Set.Ico 0 (Real.pi / a) :=
    ⟨le_rfl, div_pos Real.pi_pos ht.pos⟩
  have him : (tilt a τ x).im = 0 := by
    rw [tilt, mul_im, (axis ht x).2]
    simp [exp_im, mul_im]
  have hr : 0 < (tilt a τ x).re := Or.resolve_right (tilt_slit ht hu) (not_not.mpr him)
  rw [angle_eq, pt_zero, arg_ofReal_of_nonneg hx.le, logF, add_im, log_im,
    arg_eq_zero_iff.mpr ⟨hr.le, him⟩]
  simp

theorem axis_G (ht : Thresholds a τ) {x : ℝ} (hx : 0 < x) :
    (G τ x).re = balance τ x / (x*(F τ x).re) := by
  have hp := (axis ht x).1
  rw [G, sub_re, div_re, div_re, normSq_apply, normSq_apply, (axis ht x).2, balance]
  simp only [ofReal_re, ofReal_im, one_im, one_re, mul_zero, add_zero, zero_div]
  field_simp

theorem axis_slope (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y => y⁻¹ * angle a τ x y) (𝓝[>] (0:ℝ))
      (𝓝 (balance τ x / (x*(F τ x).re))) := by
  have hu : ((x:ℂ)).im ∈ Set.Ico 0 (Real.pi / a) :=
    ⟨le_rfl, div_pos Real.pi_pos ht.pos⟩
  have h := log_deriv ht hd (s := (x:ℂ)) (Or.inl hx) hu
  have ha : HasDerivAt (fun y => angle a τ x y) (G τ x).re 0 := by
    rw [← mul_I_im (G τ x)]
    apply imag_deriv (f := LogQ a τ ∘ fun z : ℂ => x + z*I)
    have hv := ((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const I).const_add (x:ℂ)
    have he : HasDerivAt (LogQ a τ) (G τ x) ((x:ℂ)+((0:ℝ):ℂ)*I) := by simpa
    simpa using he.comp (h := fun z : ℂ => x + z*I) ((0:ℝ):ℂ) hv
  rw [axis_G ht hx] at ha
  have he := ha.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  simpa [smul_eq_mul, axis_angle ht hx] using he

end
end MayerRatios.Threshold.Curve
