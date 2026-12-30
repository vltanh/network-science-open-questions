module

public import MayerRatios.GapIntegralBox
public import Mathlib.Analysis.Convolution

@[expose] public section

namespace MayerRatios.Jacobi.Gap

open Filter MeasureTheory
open scoped Classical
noncomputable section

variable {b s : ℝ}

def tailExp (s a : ℝ) := (Set.Ici a).indicator (fun y : ℝ => Real.exp (-s*y))

def gap (b s : ℝ) (a : Bool) (y : ℝ) : ℝ :=
  if 0 ≤ y ∧ gate b a y then Real.exp (-s*y) else 0

def scaled (b s : ℝ) (a : Bool) (n : ℕ) (L : ℝ) :=
  tailExp s 0 L * coeff b a n L

def omegaGap (b s : ℝ) :=
  (Real.exp (-3*s) + Real.exp (-6*s) - Real.exp (-b*s)) / s

lemma tail_value (s a y : ℝ) : tailExp s a y = if a ≤ y then Real.exp (-s*y) else 0 := by
  simp only [tailExp,Set.indicator,Set.mem_Ici]

lemma tail_integrable (hs : 0 < s) (a : ℝ) : Integrable (tailExp s a) volume :=
  (integrable_indicator_iff measurableSet_Ici).mpr
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) a))

lemma tail_integral (hs : 0 < s) (a : ℝ) :
    (∫ y : ℝ, tailExp s a y) = Real.exp (-a*s) / s := by
  rw [tailExp,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hs),neg_div_neg_eq,neg_mul,neg_mul,mul_comm s a]

lemma free_gap (b s : ℝ) : gap b s false = tailExp s 0 := by
  funext y
  simp [gap,gate,tail_value]

/-- The allowed gap set on the positive half-line is [3,b) union [6,∞). -/
lemma occupied_gap (hb : b ∈ Set.Icc (3:ℝ) 6) (s : ℝ) :
    gap b s true = fun y => tailExp s 3 y + tailExp s 6 y - tailExp s b y := by
  funext y
  simp only [gap,tail_value]
  by_cases hy : 0 ≤ y
  · have hg : gate b true y ↔ 3 ≤ y ∧ (b ≤ y → 6 ≤ y) := by
      simp [gate,shell,abs_of_nonneg hy]
    simp only [hy,true_and,hg]
    by_cases h₁ : 6 ≤ y
    · simp [h₁,hb.2.trans h₁,show 3 ≤ y by linarith]
    by_cases h₂ : b ≤ y
    · simp [h₁,h₂,show 3 ≤ y by linarith only [hb.1,h₂]]
    simp [h₁,h₂]
  simp [hy,show ¬3 ≤ y by linarith,show ¬6 ≤ y by linarith,show ¬b ≤ y by linarith only [hy,hb.1]]

lemma occupied_transform (hb : b ∈ Set.Icc (3:ℝ) 6) (hs : 0 < s) :
    Integrable (gap b s true) volume ∧ (∫ y, gap b s true y) = omegaGap b s := by
  rw [occupied_gap hb]
  have hi : Integrable (fun y => tailExp s 3 y + tailExp s 6 y) volume :=
    (tail_integrable hs 3).add (tail_integrable hs 6)
  refine ⟨hi.sub (tail_integrable hs b),?_⟩
  rw [integral_sub hi (tail_integrable hs b),integral_add (tail_integrable hs 3)
    (tail_integrable hs 6),tail_integral hs,tail_integral hs,tail_integral hs,omegaGap]
  ring

lemma combine (b s : ℝ) (a : Bool) (n : ℕ) (L y : ℝ) :
    tailExp s 0 L * (step b a L y * coeff b true n (L-y)) =
      gap b s a y * scaled b s true n (L-y) := by
  rw [scaled,tail_value,tail_value,gap,step]
  by_cases h : 0 ≤ y ∧ gate b a y
  · rw [ite_eq_left h]
    by_cases hy : y ≤ L
    · rw [ite_eq_left (h.1.trans hy),ite_eq_left (And.intro (Set.mem_Icc.mpr ⟨h.1,hy⟩) h.2),
        ite_eq_left (sub_nonneg.mpr hy),one_mul,← mul_assoc,← Real.exp_add]
      rw [show -s*y + -s*(L-y) = -s*L by ring]
    rw [ite_eq_right (show ¬(y ∈ Set.Icc (0:ℝ) L ∧ gate b a y) from fun q => hy q.1.2),
      ite_eq_right (mt sub_nonneg.mp hy),zero_mul,mul_zero,mul_zero]
  rw [ite_eq_right h,ite_eq_right (show ¬(y ∈ Set.Icc (0:ℝ) L ∧ gate b a y)
    from fun q => h ⟨q.1.1,q.2⟩),zero_mul,mul_zero,zero_mul]

lemma convolve (hf : Repulsive (shell b)) (s : ℝ) (a : Bool) (n : ℕ) :
    scaled b s a (n+1) = MeasureTheory.convolution (gap b s a) (scaled b s true n)
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext L
  rw [MeasureTheory.convolution_mul,scaled,recurrence hf,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (combine b s a n L))

end
end MayerRatios.Jacobi.Gap
