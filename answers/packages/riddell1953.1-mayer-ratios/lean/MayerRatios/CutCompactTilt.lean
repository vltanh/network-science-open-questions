module

public import MayerRatios.CutDefs

@[expose] public section

namespace MayerRatios.Cut.Compactness

open Filter Topology MeasureTheory Barrier Threshold Curve
open scoped Classical
noncomputable section

variable {κ : Fluid} {c d : ℝ} {s t : ℂ}

private lemma phase (hy : |s.im| < Real.pi) {a : ℝ} (ha : a ∈ Set.Icc (1:ℝ) (2*1)) :
    Real.exp (a*(-s.re)) * Real.cos (Real.pi*(a-1)) ≤
      (Complex.exp (pt 0 s.im + (a:ℂ)*(-s))).re := by
  have hr : (pt 0 s.im + (a:ℂ)*(-s)).re = a*(-s.re) := by simp [Complex.mul_re]
  have hi : (pt 0 s.im + (a:ℂ)*(-s)).im = -(s.im*(a-1)) := by
    simp only [Complex.add_im,pt_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_im,zero_mul,add_zero]
    ring
  rw [Complex.exp_re,hr,hi,Real.cos_neg,← Real.cos_abs (s.im*(a-1)),abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ha.1)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hn := sub_nonneg.mpr ha.1
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) hn)
    (mul_le_of_le_one_right Real.pi_pos.le (by linarith only [ha.2]))
    (mul_le_mul_of_nonneg_right hy.le hn)

private lemma rotated (κ : Fluid) (hy : |s.im| < Real.pi) :
    (∫ a, Real.exp (a*(-s.re)) * Real.cos (Real.pi*(a-1)) ∂κ.τ) ≤ ‖κ.β s‖ := by
  calc
    _ ≤ (Complex.exp (pt 0 s.im) * κ.β s).re := by
      rw [κ.numerator,twist,integrate_re κ.law (by fun_prop)]
      refine integral_mono_ae (finite_integral κ.law (by fun_prop))
        (finite_integral κ.law (by fun_prop)) ?_
      exact κ.law.bounds.mono fun _ ha => phase hy ha
    _ ≤ ‖Complex.exp (pt 0 s.im) * κ.β s‖ := Complex.re_le_norm _
    _ = ‖κ.β s‖ := by simp [Complex.norm_exp]

private lemma concentrated (κ : Fluid) (hc : c < 1) :
    ∀ᶠ x : ℝ in atTop, c * κ.major x <
      ∫ a, Real.exp (a*(-x)) * Real.cos (Real.pi*(a-1)) ∂κ.τ := by
  let f := fun a : ℝ => (c - Real.cos (Real.pi*(a-1))) / 2
  have hf : f 1 < 0 := by
    simp [f]
    linarith only [hc]
  have hu : ∀ a, f a ≤ 1 := by
    intro a
    unfold f
    linarith only [hc,Real.neg_one_le_cos (Real.pi*(a-1))]
  obtain ⟨b,hb⟩ := sign_atBot κ.law (f := f) (by unfold f; fun_prop) hf hu
  filter_upwards [tendsto_neg_atTop_atBot.eventually hb] with x hx
  rw [← sub_neg]
  apply neg_of_mul_neg_right _ (show 0 ≤ Real.exp (-b*(-x))/2 by positivity)
  refine lt_of_eq_of_lt ?_ hx
  rw [κ.major_eq,← integral_const_mul,
    ← integral_sub (finite_integral κ.law (by fun_prop)) (finite_integral κ.law (by fun_prop)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  change Real.exp (-b*(-x))/2 *
      (c * Real.exp (a*(-x)) - Real.exp (a*(-x)) * Real.cos (Real.pi*(a-1))) =
    Real.exp ((a-b)*(-x)) * f a
  rw [show (a-b)*(-x) = -b*(-x) + a*(-x) by ring,Real.exp_add]
  unfold f
  ring

private lemma shifted (κ : Fluid) (hd : 0 < d) (ht : s.re + d ≤ t.re) :
    ‖κ.β t‖ ≤ Real.exp (-d) * κ.major s.re := by
  refine (κ.norm t).trans ((κ.major_anti ht).trans ?_)
  rw [κ.major_eq,κ.major_eq,← integral_const_mul]
  refine integral_mono_ae (κ.major_int _) ((κ.major_int _).const_mul _) ?_
  filter_upwards [κ.law.bounds] with a ha
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right ha.1 hd.le]

private lemma separation (hd : 0 < d) (hy : |s.im| < Real.pi) (hx : 0 < s.re)
    (he : same κ s t) (ht : s.re+d ≤ t.re) (hc : c * κ.major s.re ≤ ‖κ.β s‖) :
    c ≤ (1+Real.pi/s.re) * Real.exp (-d) := by
  have ha := congrArg norm he
  rw [norm_mul,norm_mul] at ha
  have h₁ : s.re ≤ ‖t‖ :=
    ((le_add_of_nonneg_right hd.le).trans ht).trans (Complex.re_le_norm _)
  have h₂ : ‖s‖ ≤ s.re + Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hx]
    exact add_le_add le_rfl hy.le
  apply le_of_mul_le_mul_left _ (mul_pos hx (κ.major_pos s.re))
  calc
    _ = s.re * (c * κ.major s.re) := by ring
    _ ≤ s.re * ‖κ.β s‖ := mul_le_mul_of_nonneg_left hc hx.le
    _ ≤ ‖t‖ * ‖κ.β s‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    _ = ‖s‖ * ‖κ.β t‖ := ha
    _ ≤ (s.re+Real.pi) * (Real.exp (-d) * κ.major s.re) :=
      mul_le_mul h₂ (shifted κ hd ht) (norm_nonneg _) ((norm_nonneg _).trans h₂)
    _ = _ := by field_simp

/-- Positive gain is impossible far to the right, uniformly in the first strip. -/
lemma first_bound (κ : Fluid) (hd : 0 < d) :
    ∃ M : ℝ, ∀ s t : ℂ, |s.im| < Real.pi → same κ s t → s.re+d ≤ t.re → s.re ≤ M := by
  obtain ⟨c,hc,hc'⟩ := exists_between (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have hr : Tendsto (fun x : ℝ => Real.pi/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh : ∀ᶠ x : ℝ in atTop, (1+Real.pi/x) * Real.exp (-d) < c :=
    ((hr.const_add 1).mul_const (Real.exp (-d))).eventually (gt_mem_nhds (by simpa using hc))
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (((eventually_gt_atTop (0:ℝ)).and hh).and (concentrated κ hc'))
  refine ⟨M,?_⟩
  intro s t hy he ht
  by_contra! hx
  obtain ⟨⟨hp,hl⟩,ha⟩ := hM s.re hx.le
  exact hl.not_ge (separation hd hy hp he ht (ha.le.trans (rotated κ hy)))

end
end MayerRatios.Cut.Compactness
