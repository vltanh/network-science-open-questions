module

public import MayerRatios.SoftBoundsBase

@[expose] public section

namespace MayerRatios.Soft.Bounds

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {M q : ℝ}

/-- Bound short gaps by the available mass and long gaps by a uniform error. -/
lemma split_bound (hf : Law f) {F : ℝ → ℂ} {A C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ y ∈ Set.Icc (0:ℝ) 6, ‖F y‖ ≤ A * gap f y)
    (h₂ : ∀ y ∈ Set.Icc (0:ℝ) 6, 3 ≤ y → ‖F y‖ ≤ C) :
    ‖∫ y in Set.Icc (0:ℝ) 6, F y‖ ≤ A * short f + C*6 := by
  have hg : IntegrableOn (gap f) (Set.Icc (0:ℝ) 6) := by
    refine Integrable.mono' (integrableOn_const (C := 1) isCompact_Icc.measure_lt_top.ne)
      (gap_meas hf).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (gap_mem hf y).1]
    exact (gap_mem hf y).2
  let g := (Set.Icc (0:ℝ) 3).indicator (gap f)
  have hi : IntegrableOn g (Set.Icc (0:ℝ) 6) := hg.indicator measurableSet_Icc
  have hj : IntegrableOn (fun _ => C) (Set.Icc (0:ℝ) 6) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (norm_integral_le_of_norm_le ((Integrable.const_mul hi A).add hj) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change ‖F y‖ ≤ A * g y + C
    by_cases h : y ∈ Set.Icc (0:ℝ) 3
    · rw [show g y = gap f y from Set.indicator_of_mem h _]
      exact (h₁ y hy).trans (le_add_of_nonneg_right hC)
    rw [show g y = 0 from Set.indicator_of_notMem h _,mul_zero,zero_add]
    exact h₂ y hy (le_of_not_gt fun h' => h ⟨hy.1,h'.le⟩)
  simp only [Pi.add_apply]
  rw [integral_add (Integrable.const_mul hi A) hj,integral_const_mul]
  have h₃ : Set.Icc (0:ℝ) 3 ⊆ Set.Icc 0 6 := Set.Icc_subset_Icc_right (by norm_num)
  rw [show (∫ y in Set.Icc (0:ℝ) 6, g y) = short f by
    rw [short,show g = (Set.Icc (0:ℝ) 3).indicator (gap f) from rfl,
      setIntegral_indicator measurableSet_Icc,Set.inter_eq_self_of_subset_right h₃],
    setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
  norm_num
  ring

private lemma cancel (hr : Regular f p) {y : ℝ} (hy : 3 ≤ y) (s : ℂ) (n : ℕ) :
    term f s n p y = term f s n (gap f) y := by
  cases n with
  | zero => rw [term,term,hr y hy]
  | succ => rw [term,term,hr y hy,hr.same hy]

lemma regular_difference (hf : Law f) (hp : State f p) (hr : Regular f p) {A : ℝ} {n : ℕ}
    (h : ∀ y ∈ Set.Icc (0:ℝ) 6, ‖term f s n p y - term f s n (gap f) y‖ ≤ A * gap f y) :
    ‖corr f s n p - corr f s n (gap f)‖ ≤ A * short f := by
  rw [value,value,← integral_sub (term_int hf hp s n) (term_int hf (gap_state hf) s n)]
  refine (split_bound hf (C := 0) le_rfl h ?_).trans_eq (by ring)
  intro y _ hy
  rw [cancel hr hy,sub_self,norm_zero]

lemma initial_difference (hp : State f p) (hs : ‖s‖ ≤ M) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 6) :
    ‖term f s 0 p y - term f s 0 (gap f) y‖ ≤ Real.exp (6*M) * gap f y := by
  rw [term,term,← mul_sub,sub_sub_sub_cancel_left,← Complex.ofReal_sub,norm_mul,
    Complex.norm_of_nonneg (sub_nonneg.mpr (hp.bounds y hy.1).2)]
  exact mul_le_mul (exp_bound hs hy) (sub_le_self _ (hp.bounds y hy.1).1)
    (sub_nonneg.mpr (hp.bounds y hy.1).2) (Real.exp_pos _).le

lemma next_short (hf : Law f) (hp : State f p) (hs : ‖s‖ ≤ M)
    {A : ℝ} {n : ℕ} (hA : 0 ≤ A) (h : ∀ v, State f v → ‖corr f s n v‖ ≤ A)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 6) :
    ‖term f s (n+1) p y‖ ≤ (Real.exp (6*M)*(A+A))*gap f y := by
  have he := (norm_sub_le (corr f s n (place f p y)) (corr f s n (gap f))).trans
    (add_le_add (h _ (hp.next hf hy.1)) (h _ (gap_state hf)))
  refine (next_norm hp hs hy he).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (hp.bounds y hy.1).2 (by positivity)

lemma next_long (hf : Law f) (hp : State f p) (hs : ‖s‖ ≤ M)
    {C : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (h : ∀ v, State f v → Regular f v → ‖corr f s n v - corr f s n (gap f)‖ ≤ C)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 6) (hl : 3 ≤ y) :
    ‖term f s (n+1) p y‖ ≤ Real.exp (6*M)*C := by
  refine (next_norm hp hs hy (h _ (hp.next hf hy.1) (hp.long hl))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.exp_pos _).le (hp.le hf hy.1)) hC

end
end MayerRatios.Soft.Bounds
