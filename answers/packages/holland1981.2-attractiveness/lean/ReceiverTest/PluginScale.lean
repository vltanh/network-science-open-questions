module

public import ReceiverTest.ProjectedLimits

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Plugin

open Projection

lemma variance_limit (a : ℝ) (ha : 0 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun d => projectedVariance d/d^2) (𝓝[Set.Ioi 0] a) (𝓝 c) := by
  rcases ha.eq_or_lt with ha|ha
  · subst a
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    exact ⟨_,by positivity,projected_small⟩
  have h := projected_cont.continuousAt (Ioi_mem_nhds ha)
  exact ⟨projectedVariance a / a^2,div_pos (residual_pos _ ha) (pow_pos ha 2),
    (h.div (continuousAt_id.pow 2) (pow_ne_zero 2 ha.ne')).continuousWithinAt⟩

lemma scale_growth {k : ℕ → ℕ} {d : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ᶠ i in atTop, 0 < d i) (hlim : Tendsto d atTop (𝓝 a))
    (ht : Tendsto (fun i => (k i:ℝ)*d i^2) atTop atTop) :
    Tendsto (fun i => Real.sqrt (k i) * Real.sqrt (projectedVariance (d i))) atTop atTop := by
  obtain ⟨c,hc,h⟩ := variance_limit a ha
  have h' := h.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,hd⟩)
  refine (Real.tendsto_sqrt_atTop.comp (ht.atTop_mul_pos hc h')).congr' ?_
  filter_upwards [hd] with i hi
  simp only [Function.comp_apply,show (k i:ℝ)*d i^2*(projectedVariance (d i)/d i^2) =
    k i * projectedVariance (d i) by field_simp,Real.sqrt_mul (Nat.cast_nonneg _)]

lemma scale_ratio {d v : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ᶠ i in atTop, 0 < d i) (hlim : Tendsto d atTop (𝓝 a))
    (hr : Tendsto (fun i => v i / d i) atTop (𝓝 1)) :
    Tendsto (fun i => Real.sqrt (projectedVariance (v i)) /
      Real.sqrt (projectedVariance (d i))) atTop (𝓝 1) := by
  have hv : ∀ᶠ i in atTop, 0 < v i := by
    filter_upwards [hd,hr.eventually_const_lt zero_lt_one] with i hi hi'
    exact (zero_mul (d i)) ▸ (lt_div_iff₀ hi).mp hi'
  have hlim' : Tendsto v atTop (𝓝 a) := by
    have h := hr.mul hlim
    rw [one_mul] at h
    exact h.congr' (hd.mono fun i hi => div_mul_cancel₀ _ hi.ne')
  obtain ⟨c,hc,h⟩ := variance_limit a ha
  have h₁ := (h.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,hd⟩)).sqrt
  have h₂ := (h.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim',hv⟩)).sqrt
  have hr' := (h₂.div h₁ (Real.sqrt_pos.mpr hc).ne').mul hr
  rw [div_self (Real.sqrt_pos.mpr hc).ne',one_mul] at hr'
  refine hr'.congr' ?_
  filter_upwards [hd,hv] with i hi hi'
  have hd' := residual_pos _ hi
  have hv' := residual_pos _ hi'
  simp only [Pi.div_apply,Function.comp_apply,Real.sqrt_div hd'.le,Real.sqrt_div hv'.le,
    Real.sqrt_sq hi.le,Real.sqrt_sq hi'.le]
  field_simp

lemma count_growth {k : ℕ → ℕ} {d : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ᶠ i in atTop, 0 < d i) (hlim : Tendsto d atTop (𝓝 a))
    (ht : Tendsto (fun i => (k i:ℝ)*d i^2) atTop atTop) :
    Tendsto (fun i => (k i:ℝ)*d i) atTop atTop := by
  have hp : 0 < a+1 := by positivity
  apply tendsto_atTop_mono' atTop _ (ht.atTop_mul_const (inv_pos.mpr hp))
  filter_upwards [hd,hlim.eventually_lt_const (show a < a+1 by linarith)] with i hi hu
  rw [← div_eq_mul_inv,div_le_iff₀ hp,mul_assoc,sq]
  gcongr

lemma total_relative {k : ℕ → ℕ} {d N : ℕ → ℝ} (H : ℝ)
    (hk : ∀ᶠ i in atTop, 0 < k i) (hd : ∀ᶠ i in atTop, 0 < d i)
    (ht : Tendsto (fun i => (k i:ℝ)*d i) atTop atTop)
    (h : ∀ᶠ i in atTop, (N i - k i * d i)^2 ≤ H*(k i*d i)) :
    Tendsto (fun i => N i / (k i:ℝ) / d i) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun i => (N i / (k i:ℝ) / d i - 1)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ (ht.const_div_atTop H)
    filter_upwards [hk,hd,h] with i hn hi h'
    rw [div_div,div_sub_one (by positivity : (k i:ℝ)*d i ≠ 0),div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (k i:ℝ)*d i) using 1
    ring
  have h₂ : Tendsto (fun i => N i / (k i:ℝ) / d i - 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using h₁.sqrt
  simpa only [sub_add_cancel,zero_add] using h₂.add_const 1

end Plugin

end ReceiverTest
