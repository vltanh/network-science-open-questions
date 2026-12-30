module

public import MayerRatios.BarrierLapBox
public import Mathlib.Analysis.Convolution

@[expose] public section

namespace MayerRatios.Barrier.Interval

open Filter MeasureTheory Jacobi
open scoped Classical
noncomputable section

variable {f : Space 1 → ℝ} {s : ℂ}

def tailExp (s : ℂ) (a : ℝ) := (Set.Ici a).indicator (fun y : ℝ => Complex.exp (-s*y))

def gap (f : Space 1 → ℝ) (s : ℂ) (a : Bool) (y : ℝ) : ℂ :=
  tailExp s 0 y * gate f a (fun _ => y)

def scaled (f : Space 1 → ℝ) (s : ℂ) (a : Bool) (n : ℕ) (L : ℝ) : ℂ :=
  tailExp s 0 L * coeff f a n L

def omegaGap (f : Space 1 → ℝ) (s : ℂ) := ∫ y, gap f s true y

lemma tail_value (s : ℂ) (a y : ℝ) :
    tailExp s a y = if a ≤ y then Complex.exp (-s*y) else 0 := by
  simp only [tailExp,Set.indicator,Set.mem_Ici]

lemma tail_integrable (hs : 0 < s.re) (a : ℝ) : Integrable (tailExp s a) volume :=
  (integrable_indicator_iff measurableSet_Ici).mpr
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) a))

lemma tail_integral (hs : 0 < s.re) (a : ℝ) :
    (∫ y : ℝ, tailExp s a y) = Complex.exp (-s*a) / s := by
  rw [tailExp,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs),neg_div_neg_eq]

lemma free_gap (f : Space 1 → ℝ) (s : ℂ) : gap f s false = tailExp s 0 := by
  funext y
  simp [gap,gate]

lemma occupied_gap (hf : Repulsive f) (hs : 0 < s.re) :
    Integrable (gap f s true) volume := by
  have hm : Measurable (fun y : ℝ => (gate f true (fun _ => y) : ℂ)) := by
    exact Complex.continuous_ofReal.measurable.comp (measurable_const.sub
      (hf.meas.comp (Measurable.of_eval (fun _ => measurable_id))))
  apply (tail_integrable hs _).mul_bdd (c := 1) hm.aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [Complex.norm_real,gate,ite_eq_left rfl,Real.norm_of_nonneg (sub_nonneg.mpr (hf.le_one _))]
  exact sub_le_self _ (hf.nonneg _)

lemma omega_integral (f : Space 1 → ℝ) (s : ℂ) :
    omegaGap f s =
      ∫ y in Set.Ici (0:ℝ), Complex.exp (-s*y) * ((1-f (fun _ => y) : ℝ) : ℂ) := by
  rw [omegaGap,← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  rw [gap,tailExp,Set.indicator_mul_left]
  rfl

lemma combine (f : Space 1 → ℝ) (s : ℂ) (a : Bool) (n : ℕ) (L y : ℝ) :
    tailExp s 0 L * ((step f a L y * coeff f true n (L-y) : ℝ) : ℂ) =
      gap f s a y * scaled f s true n (L-y) := by
  rw [scaled,gap,tail_value,tail_value,tail_value,step]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]
    by_cases hl : y ≤ L
    · rw [ite_eq_left (hy.trans hl),ite_eq_left (Set.mem_Icc.mpr ⟨hy,hl⟩),
        ite_eq_left (sub_nonneg.mpr hl),Complex.ofReal_mul,Complex.ofReal_sub,
        mul_mul_mul_comm,← Complex.exp_add]
      rw [show -s*y + -s*((L:ℂ)-y) = -s*L by ring]
    rw [ite_eq_right (show y ∉ Set.Icc (0:ℝ) L from fun q => hl q.2),
      ite_eq_right (mt sub_nonneg.mp hl),zero_mul,Complex.ofReal_zero,mul_zero,zero_mul,mul_zero]
  rw [ite_eq_right hy,ite_eq_right (show y ∉ Set.Icc (0:ℝ) L from fun q => hy q.1),
    zero_mul,Complex.ofReal_zero,mul_zero,zero_mul,zero_mul]

lemma convolve (hf : Nearest f) (s : ℂ) (a : Bool) (n : ℕ) :
    scaled f s a (n+1) = MeasureTheory.convolution (gap f s a) (scaled f s true n)
      (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext L
  rw [MeasureTheory.convolution_mul,scaled,recurrence hf,← integral_complex_ofReal,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (combine f s a n L))

end
end MayerRatios.Barrier.Interval
