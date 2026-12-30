module

public import MayerRatios.SwitchPhase

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Compactness

open Barrier

variable {p δ : ℝ} {s t : ℂ}

lemma barrier_bounds (hp : 0 < p) (hp' : p ≤ 1) (s : ℂ) :
    p * Real.exp (-s.re) * (1-q p s.re) ≤ ‖B 1 p s‖ ∧
    ‖B 1 p s‖ ≤ p * Real.exp (-s.re) * (1+q p s.re) := by
  let a := (q p s.re:ℂ) * Complex.exp (-(s.im:ℂ)*Complex.I)
  have ha : ‖a‖ = q p s.re := by
    simp [a, Phase.qpos hp hp' s.re,
      Complex.norm_exp, Complex.mul_re]
  have hl := norm_sub_le_norm_add (1:ℂ) a
  have hu := norm_add_le (1:ℂ) a
  rw [ha, norm_one] at hl hu
  rw [Phase.Bfactor hp, norm_mul, norm_mul, Complex.norm_of_nonneg hp.le,
    Complex.norm_exp, Complex.neg_re]
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),
    mul_le_mul_of_nonneg_left hu (by positivity)⟩

lemma shifted_bound (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ)
    (ht : s.re+δ ≤ t.re) :
    ‖B 1 p t‖ ≤ p * (Real.exp (-s.re) * Real.exp (-δ)) * (1+q p s.re) := by
  have he := Real.exp_le_exp.mpr (neg_le_neg ht)
  rw [neg_add, Real.exp_add] at he
  have hw : q p t.re ≤ q p s.re := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg ((le_add_of_nonneg_right hd.le).trans ht)))
        (div_nonneg (sub_nonneg.mpr hp') hp.le)
  exact (barrier_bounds hp hp' _).2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left he hp.le) (add_le_add le_rfl hw)
      (add_nonneg zero_le_one (Phase.qpos hp hp' _)) (by positivity))

lemma separation_bound (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ)
    (hs : s ∈ region p) (hx : 0 < s.re) (he : pair p s t) (ht : s.re+δ ≤ t.re) :
    1-q p s.re ≤ (1+Real.pi/s.re) * Real.exp (-δ) * (1+q p s.re) := by
  have ha := congrArg norm he
  rw [norm_mul, norm_mul] at ha
  have h₁ : s.re ≤ ‖t‖ :=
    ((le_add_of_nonneg_right hd.le).trans ht).trans (Complex.re_le_norm _)
  have h₂ : ‖s‖ ≤ s.re + Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hx, abs_of_nonneg hs.1]
    exact add_le_add le_rfl hs.2.1
  apply le_of_mul_le_mul_left _ (mul_pos hx (mul_pos hp (Real.exp_pos (-s.re))))
  calc
    _ ≤ s.re * ‖B 1 p s‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (barrier_bounds hp hp' _).1 hx.le
    _ ≤ ‖t‖ * ‖B 1 p s‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    _ = ‖s‖ * ‖B 1 p t‖ := ha
    _ ≤ (s.re+Real.pi) * (p * (Real.exp (-s.re) * Real.exp (-δ)) * (1+q p s.re)) :=
      mul_le_mul h₂ (shifted_bound hp hp' hd ht) (norm_nonneg _)
        ((norm_nonneg _).trans h₂)
    _ = _ := by field_simp

lemma far (p : ℝ) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1+Real.pi/x) * Real.exp (-δ) * (1+q p x) < 1-q p x := by
  have hq : Tendsto (q p) atTop (𝓝 0) := by
    unfold q
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (ratio p)
  have hr : Tendsto (fun x : ℝ => Real.pi/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  exact (((hr.const_add 1).mul_const (Real.exp (-δ))).mul (hq.const_add 1)).eventually_lt
    (hq.const_sub 1) (by simpa)

lemma first_bound (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) :
    ∃ M : ℝ, ∀ s t, s ∈ region p → pair p s t → s.re+δ ≤ t.re → s.re ≤ M := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and (far p hd))
  refine ⟨M, ?_⟩
  intro s t hs he ht
  by_contra! hx
  have h := hM s.re hx.le
  exact h.2.not_ge (separation_bound hp hp' hd hs h.1 he ht)

end Compactness

end
end MayerRatios.Switch
