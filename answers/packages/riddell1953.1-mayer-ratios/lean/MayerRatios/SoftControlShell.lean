module

public import MayerRatios.SoftBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace MayerRatios.Soft.Polydisk

open Filter Topology MeasureTheory Slit Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {s z : ℂ} {R b q : ℝ}

private lemma primitive (s : ℂ) {a b : ℝ} (h : a ≤ b) :
    s * (∫ y in Set.Ico a b, Complex.exp (-s*y)) =
      Complex.exp (-s*a) - Complex.exp (-s*b) := by
  have hd (y : ℝ) (_ : y ∈ Set.Ioo a b) :
      HasDerivAt (fun t : ℝ => -Complex.exp (-s*t)) (s * Complex.exp (-s*y)) y := by
    convert (((hasDerivAt_id' y).ofReal_comp.const_mul (-s)).cexp.neg) using 1
    push_cast
    ring
  have hc : Continuous (fun t : ℝ => -Complex.exp (-s*t)) := by fun_prop
  have hi : Continuous (fun t : ℝ => s * Complex.exp (-s*t)) := by fun_prop
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hc.continuousOn hd
    (hi.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le h,← integral_Ico_eq_integral_Ioc,integral_const_mul] at hg
  rw [hg]
  ring

private lemma excluded (hb : b ∈ Set.Icc (3:ℝ) 6) (s : ℂ)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 6) :
    Bounds.term (shell b) s 0 (gap (shell b)) y =
      (Set.Ico (0:ℝ) 3).indicator (fun y => Complex.exp (-s*y)) y +
      (Set.Ico b 6).indicator (fun y => Complex.exp (-s*y)) y := by
  simp only [Bounds.term,gap,shell,abs_of_nonneg hy.1,Set.indicator,Set.mem_Ico,
    hy.1,true_and]
  by_cases h : y < 3
  · simp [h,(h.trans_le hb.1).not_ge]
  by_cases k : b ≤ y ∧ y < 6 <;> simp [h,k]

lemma shell_value (hb : b ∈ Set.Icc (3:ℝ) 6) (s : ℂ) :
    1 - s * corr (shell b) s 0 (gap (shell b)) = factor b s := by
  let e := fun y : ℝ => Complex.exp (-s*y)
  have hi : IntegrableOn e (Set.Icc (0:ℝ) 6) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by unfold e; fun_prop)
  have h₃ : Set.Ico (0:ℝ) 3 ⊆ Set.Icc 0 6 :=
    Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num))
  have hb' : Set.Ico b 6 ⊆ Set.Icc 0 6 :=
    fun _ hy => ⟨le_trans (by linarith only [hb.1] : 0 ≤ b) hy.1,hy.2.le⟩
  have he : corr (shell b) s 0 (gap (shell b)) =
      (∫ y in Set.Ico 0 3, e y) + ∫ y in Set.Ico b 6, e y := by
    rw [Bounds.value,setIntegral_congr_fun measurableSet_Icc (fun _ hy => excluded hb s hy)]
    rw [integral_add (hi.indicator measurableSet_Ico) (hi.indicator measurableSet_Ico),
      setIntegral_indicator measurableSet_Ico,setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_self_of_subset_right h₃,Set.inter_eq_self_of_subset_right hb']
  rw [he,mul_add]
  unfold e
  rw [primitive s (by norm_num : (0:ℝ) ≤ 3),primitive s hb.2,factor]
  push_cast
  rw [mul_zero,Complex.exp_zero]
  ring_nf

private lemma shell_law (b : ℝ) : Law (shell b) := by
  refine ⟨gas_shell b,fun x hx => ?_⟩
  simp [shell,hx.not_gt,show ¬|x 0| < 3 by linarith]

private lemma difference_int (hf : Law f) (b : ℝ) :
    IntegrableOn (fun y : ℝ => |f (fun _ => y) - shell b (fun _ => y)|) (Set.Icc (0:ℝ) 6) := by
  have hm : Measurable (fun y : ℝ => (fun _ => y : Space 1)) := Measurable.of_eval fun _ =>
    measurable_id
  have hm' := (hf.meas.comp hm).sub ((gas_shell b).meas.comp hm)
  refine Integrable.mono' (integrableOn_const (C := (1:ℝ)) isCompact_Icc.measure_lt_top.ne)
    (continuous_abs.measurable.comp hm').aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (abs_nonneg _),abs_le]
  have h₁ := hf.nonneg (fun _ => y)
  have h₂ := hf.le_one (fun _ => y)
  have h₃ := (gas_shell b).nonneg (fun _ => y)
  have h₄ := (gas_shell b).le_one (fun _ => y)
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma short_le_distance (hf : Law f) (b : ℝ) : short f ≤ distance b f := by
  have he : short f = ∫ y in Set.Ico (0:ℝ) 3,
      |f (fun _ => y) - shell b (fun _ => y)| := by
    rw [short,integral_Icc_eq_integral_Ico]
    refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
    rw [show shell b (fun _ => y) = 1 by simp [shell,abs_of_nonneg hy.1,hy.2],
      abs_of_nonpos (sub_nonpos.mpr (hf.le_one _)),neg_sub]
    rfl
  rw [he,distance]
  exact setIntegral_mono_set (difference_int hf b) (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun _ hy => ⟨hy.1,hy.2.le.trans (by norm_num)⟩)

lemma zero_error (hf : Law f) (b : ℝ) (hs : ‖s‖ ≤ R) :
    ‖corr f s 0 (gap f) - corr (shell b) s 0 (gap (shell b))‖ ≤
      Real.exp (6*R)*distance b f := by
  have hv := shell_law b
  rw [Bounds.value,Bounds.value,← integral_sub (Bounds.term_int hf (gap_state hf) s 0)
    (Bounds.term_int hv (gap_state hv) s 0),distance,← integral_const_mul]
  refine norm_integral_le_of_norm_le (Integrable.const_mul (difference_int hf b) _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [Bounds.term,gap,Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel]
  rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Bounds.exp_bound hs hy) (abs_nonneg _)

end
end MayerRatios.Soft.Polydisk
