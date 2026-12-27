module

public import ShiftGap.Moments

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

abbrev triples (ν : Measure ℝ) := (ν.prod ν).prod ν

def firstK (t : (ℝ × ℝ) × ℝ) := kernel (-t.1.1) t.1.2 t.2
def nextK (t : (ℝ × ℝ) × ℝ) := kernel (-t.1.2) t.1.1 t.2
def lastK (t : (ℝ × ℝ) × ℝ) := kernel (-t.2) t.1.1 t.1.2

theorem int_three (h : Normalized μ) :
    Integrable firstK (triples μ) ∧ Integrable nextK (triples μ) ∧
    Integrable lastK (triples μ) := by
  have e := ((((h.second.comp_fst μ).comp_fst μ).fun_add
    ((h.second.comp_snd μ).comp_fst μ)).fun_add (h.second.comp_snd (μ.prod μ))).mul_const 2
  have bd : ∀ x y z : ℝ, kernel (-x) y z ≤ (x^2 + y^2 + z^2)*2 := by
    intro x y z
    rw [kernel, div_le_iff₀ (by norm_num : (0:ℝ)<2), abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x+z),
      sq_nonneg (x-y), sq_nonneg (x-z)]
  refine ⟨e.mono' ?_ ?_, e.mono' ?_ ?_, e.mono' ?_ ?_⟩
  · exact (show Continuous firstK by unfold firstK kernel; fun_prop).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ firstK t by unfold firstK kernel; positivity)]
    exact bd _ _ _
  · exact (show Continuous nextK by unfold nextK kernel; fun_prop).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ nextK t by unfold nextK kernel; positivity)]
    unfold nextK
    linarith only [bd t.1.2 t.1.1 t.2]
  · exact (show Continuous lastK by unfold lastK kernel; fun_prop).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ lastK t by unfold lastK kernel; positivity)]
    unfold lastK
    linarith only [bd t.2 t.1.1 t.1.2]

theorem int_anchor (h : Normalized μ) :
    Integrable (fun x => cost μ (-x)) μ :=
  (int_three h).2.2.integral_prod_right

theorem anchors (h : Normalized μ) :
    (∫ t, firstK t ∂triples μ) = (∫ x, cost μ (-x) ∂μ) ∧
    (∫ t, nextK t ∂triples μ) = (∫ x, cost μ (-x) ∂μ) ∧
    (∫ t, lastK t ∂triples μ) = (∫ x, cost μ (-x) ∂μ) := by
  obtain ⟨a,b,d⟩ := int_three h
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_prod _ a, integral_prod _ a.integral_prod_left]
    apply integral_congr_ae
    filter_upwards with x
    rw [cost, integral_prod _ (int_kernel h (-x))]
    rfl
  · rw [integral_prod _ b, integral_prod_symm _ b.integral_prod_left]
    apply integral_congr_ae
    filter_upwards with x
    rw [cost, integral_prod _ (int_kernel h (-x))]
    rfl
  · rw [integral_prod_symm _ d]
    rfl

def squaredSum (t : (ℝ × ℝ) × ℝ) :=
  (t.1.1 - t.1.2)^2 + (t.2 + -t.1.2)^2 + (t.2 + -t.1.1)^2

theorem dom_sum (t : (ℝ × ℝ) × ℝ) :
    squaredSum t ≤ (firstK t + nextK t + lastK t)*2 := by
  unfold squaredSum firstK nextK lastK
  linarith only [line_three t.1.1 t.1.2 t.2]

theorem eval_sum (h : Normalized μ) :
    Integrable squaredSum (triples μ) ∧ (∫ t, squaredSum t ∂triples μ) = 6 := by
  obtain ⟨a,b,d⟩ := int_three h
  have i : Integrable squaredSum (triples μ) := by
    apply (((a.fun_add b).fun_add d).mul_const 2).mono'
    · exact (show Continuous squaredSum by unfold squaredSum; fun_prop).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ squaredSum t by unfold squaredSum; positivity)]
      exact dom_sum t
  refine ⟨i, ?_⟩
  have inside : ∀ p : ℝ × ℝ, (∫ z, squaredSum (p,z) ∂μ) =
      (p.1-p.2)^2 + (1+p.2^2) + (1+p.1^2) := by
    intro p
    simp only [squaredSum]
    rw [integral_add ((integrable_const _).fun_add (int_square h _)) (int_square h _),
      integral_add (integrable_const _) (int_square h _), moment_square h, moment_square h]
    simp
  have j := (integrable_const (μ := μ) (1:ℝ)).fun_add h.second
  have e : (∫ x, 1 + x^2 ∂μ) = 2 := by
    rw [integral_add (integrable_const _) h.second, h.moment]
    norm_num
  rw [integral_prod _ i]
  simp_rw [inside]
  rw [integral_add ((int_pair_square h).fun_add (j.comp_snd μ)) (j.comp_fst μ),
    integral_add (int_pair_square h) (j.comp_snd μ), moment_pair h,
    integral_prod _ (j.comp_snd μ), integral_prod_symm _ (j.comp_fst μ)]
  simp [e]
  norm_num

/-- Averaging over an independent shift gives a unit lower bound. See `thm:anchor`. -/
theorem random_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ) :
    1 ≤ ∫ x, cost μ (-x) ∂μ := by
  obtain ⟨a,b,d⟩ := int_three h
  obtain ⟨ea,eb,ed⟩ := anchors h
  obtain ⟨i,t⟩ := eval_sum h
  have r := integral_mono i (((a.fun_add b).fun_add d).mul_const 2) dom_sum
  rw [t, integral_mul_const, integral_add (a.fun_add b) d, integral_add a b, ea, eb, ed] at r
  linarith only [r]

end ShiftGap
