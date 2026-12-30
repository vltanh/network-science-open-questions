module

public import MayerRatios.SlitDefs
public import MayerRatios.MatrixFailure

@[expose] public section

namespace MayerRatios.Slit

open MeasureTheory Jacobi Jacobi.Gap

/-- Every allowed gap is at least three, so increasing the Laplace parameter
by a positive amount decreases the transform by a uniform factor. -/
lemma transform_strict {b : ℝ} (hb : b ∈ Set.Icc (3:ℝ) 6) :
    StrictAntiOn (omegaGap b) (Set.Ioi (0:ℝ)) := by
  intro p hp q hq hpq
  have he (y : ℝ) : gap b q true y ≤ Real.exp (3*(p-q)) * gap b p true y := by
    unfold gap
    split
    · rename_i h
      have hy : 3 ≤ y := hard_gap (x := fun _ => y) h.1 (h.2 rfl)
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr hy)]
    rw [mul_zero]
  obtain ⟨hi,hi'⟩ := occupied_transform hb hp
  obtain ⟨hj,hj'⟩ := occupied_transform hb hq
  have hh := integral_mono hj (hi.const_mul _) he
  rw [integral_const_mul,hi',hj'] at hh
  exact hh.trans_lt (mul_lt_of_lt_one_left (weight_pos hb hp)
    (Real.exp_lt_one_iff.mpr (by linarith only [hpq])))

/-- The gap equation on the positive real ray uniquely determines its pressure. -/
theorem physical_inverse (b : ℝ) (hb : b ∈ Set.Icc (3:ℝ) 6)
    (t : ℝ) (p : ℝ) (hp : 0 < p)
    (he : p = Real.exp t * (Real.exp (-3*p) + Real.exp (-6*p) - Real.exp (-b*p))) :
    physicalPressure (shell b) t = p := by
  obtain ⟨hf,hP⟩ := shellPressure b hb
  let P := physicalPressure (shell b) t
  have h : P = Real.exp t * numerator b P := hP t
  have h₀ : 0 ≤ P := ((thermodynamic (by decide) hf).2.1 t).1
  have h₁ : 0 < P := by
    refine lt_of_le_of_ne h₀ fun hz => ?_
    rw [← hz] at h
    simp [numerator] at h
    exact (Real.exp_pos t).ne h
  have inverse (r : ℝ) (hr : 0 < r) (heq : r = Real.exp t * numerator b r) :
      Real.exp t * omegaGap b r = 1 := by
    change Real.exp t * (numerator b r / r) = 1
    rw [← mul_div_assoc,← heq,div_self hr.ne']
  apply (transform_strict hb).injOn h₁ hp
  exact mul_left_cancel₀ (Real.exp_pos t).ne' ((inverse P h₁ h).trans (inverse p hp he).symm)

end MayerRatios.Slit
