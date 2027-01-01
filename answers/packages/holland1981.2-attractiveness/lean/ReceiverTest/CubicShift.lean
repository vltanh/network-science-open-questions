module

public import ReceiverTest.CubicMean

@[expose] public section

namespace ReceiverTest.Cubic

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

variable {S : Type} [Fintype S] {w u : S → ℝ}

lemma shift₂ (hw : ∑ s, w s = 1) (hu : avg w u = 0) (b : ℝ) :
    avg w (fun s => (b+u s)^2) = b^2 + avg w (fun s => u s ^ 2) := by
  have h (s) : (b+u s)^2 = b^2 + 2*b*u s + u s^2 := by ring
  simp only [h,avg_add,avg_const hw,avg_left,hu,mul_zero,add_zero]

lemma shift₃ (hw : ∑ s, w s = 1) (hu : avg w u = 0) (b : ℝ) :
    avg w (fun s => (b+u s)^3) =
      b^3 + 3*b*avg w (fun s => u s ^ 2) + avg w (fun s => u s ^ 3) := by
  have h (s) : (b+u s)^3 = b^3 + 3*b^2*u s + 3*b*u s^2 + u s^3 := by ring
  simp only [h,avg_add,avg_const hw,avg_left,hu,mul_zero,add_zero]

lemma shift₄ (hw : ∑ s, w s = 1) (hu : avg w u = 0) (b : ℝ) :
    avg w (fun s => (b+u s)^4) =
      b^4 + 6*b^2*avg w (fun s => u s ^ 2) + 4*b*avg w (fun s => u s ^ 3) +
        avg w (fun s => u s ^ 4) := by
  have h (s) : (b+u s)^4 = b^4 + 4*b^3*u s + 6*b^2*u s^2 + 4*b*u s^3 + u s^4 := by ring
  simp only [h,avg_add,avg_const hw,avg_left,hu,mul_zero,add_zero]

lemma abs_cube_bound {a : ℝ} (hw : ∀ s, 0 ≤ w s) (hu : ∀ s, |u s| ≤ a) :
    |avg w (fun s => u s^3)| ≤ a * avg w (fun s => u s^2) := by
  refine (avg_abs hw _).trans ?_
  rw [← avg_left]
  apply avg_mono hw
  intro s
  rw [show u s ^ 3 = u s * u s^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (u s))]
  exact mul_le_mul_of_nonneg_right (hu s) (sq_nonneg _)

lemma fourth_bound {a : ℝ} (hw : ∀ s, 0 ≤ w s) (hu : ∀ s, |u s| ≤ a) :
    avg w (fun s => u s^4) ≤ a^2 * avg w (fun s => u s^2) := by
  rw [← avg_left]
  apply avg_mono hw
  intro s
  have h := pow_le_pow_left₀ (abs_nonneg _) (hu s) 2
  rw [sq_abs] at h
  rw [show u s ^ 4 = u s ^ 2 * u s ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end

end ReceiverTest.Cubic
