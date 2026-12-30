module

public import PerfectMark.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PerfectMark



/-- The mass deficit of the cyclic marking is exponentially small. See `lem:mark`. -/
theorem marked (x : ℝ) (hx : 0 ≤ x) :
    profile x ≤ 1 ∧ |profile x-1| ≤ 6*Real.exp (-x) := by
  have hl : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hu : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h : profile x ≤ 1 := by
    unfold profile
    nlinarith [mul_le_of_le_one_right hl hu,
      mul_le_of_le_one_right hl (Real.cos_le_one x)]
  refine ⟨h, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  unfold profile
  nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hl]

/-- An exponential tilt bounds the total number of marks. See `lem:tilt`. -/
theorem markedTilt {I : Type} [Fintype I] (t b : I → ℝ) (s : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ profile (Real.exp s*t i))
    (ht : ∀ i, 0 ≤ t i) :
    (∏ i, Real.exp ((Real.exp s-1)*t i)*b i) ≤
      Real.exp ((Real.exp s-1)*∑ i, t i) := by
  rw [Finset.mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · exact fun i _ => mul_nonneg (Real.exp_pos _).le (hb i)
  · intro i _
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      ((hu i).trans (marked _ (mul_nonneg (Real.exp_pos _).le (ht i))).1)

end PerfectMark
