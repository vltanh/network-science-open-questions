module

public import ShiftGap.Witness

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem cubic_mono {u r : ℝ} (hu : 0 ≤ u) (h : u < r) :
    u^2 * (1+u) < r^2 * (1+r) := by
  have h₁ : u^2 < r^2 := by nlinarith
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r))

/-- The cubic constraint and the atomic example enclose the infimum. See `thm:interval`. -/
theorem interval {r : ℝ} (hr : 0 ≤ r) (hc : r^2 * (1 + r) ≤ 1) :
    4 * r^2 ≤ kappa ∧ kappa ≤ 324/125 := by
  obtain ⟨p,h,b,_⟩ := sharp_witness
  let S := {v : ℝ | ∃ (μ : Measure ℝ) (u : ℝ),
    IsProbabilityMeasure μ ∧ Normalized μ ∧ Bounds μ u ∧ v = 4 * u ^ 2}
  have ub : (324:ℝ)/125 ∈ S :=
    ⟨witness, _, p, h, b, by linarith only [root_five]⟩
  have lb : ∀ v ∈ S, 4 * r^2 ≤ v := by
    rintro v ⟨μ,u,p',h',b',rfl⟩
    have e := cubic h' b'
    have a : r ≤ u := le_of_not_gt (fun t => (cubic_mono b'.1 t).not_ge (hc.trans e))
    nlinarith
  exact ⟨le_csInf ⟨_,ub⟩ lb, csInf_le ⟨_,lb⟩ ub⟩

end ShiftGap
