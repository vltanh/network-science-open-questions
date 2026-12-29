module

public import EvenFactors.Closure

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EvenFactors

variable {V : Type}

private theorem variance_pos (q z : ℝ) (hq : 1 ≤ q) (hz : 0 < z) :
    0 < variance q z := by
  have hq0 : 0 < q := by linarith
  have hq1 := sub_nonneg.mpr hq
  have hp : 0 < partition q z := by unfold partition; positivity
  have he : variance q z = (q*(q-1)/2*(2*q*z+4*z^2) + 2*q*z^3)/(partition q z)^2 := by
    unfold variance mean
    field_simp
    unfold partition
    ring
  rw [he]
  positivity

/-- The tilted overlap variance satisfies the two group bounds. See `lem:tilt`. -/
theorem tilt (q z : ℝ) (hq : q = 1 ∨ 2 ≤ q) (hz : 0 < z) :
    0 < variance q z ∧
    variance q z < mean q z * (2-mean q z) / 2 ∧
    variance q z ≤ (2-mean q z) * (q-2+mean q z) / q := by
  have hq1 : 1 ≤ q := by rcases hq with h | h <;> linarith
  have hq0 : 0 < q := by linarith
  have hq' := sub_nonneg.mpr hq1
  have hp : 0 < partition q z := by unfold partition; positivity
  refine ⟨variance_pos q z hq1 hz, ?_, ?_⟩
  · have he : mean q z * (2-mean q z)/2 - variance q z =
        q*(q+1)*z^2 / (partition q z)^2 := by
      unfold variance mean
      field_simp
      unfold partition
      ring
    apply sub_pos.mp
    rw [he]
    positivity
  · have he : (2-mean q z)*(q-2+mean q z)/q - variance q z =
        q*(q-1)*((q-1)*(q-2)/2 + 2*(q-2)*z + 3*z^2) / (partition q z)^2 := by
      unfold variance mean
      field_simp
      unfold partition
      ring
    apply sub_nonneg.mp
    rw [he]
    rcases hq with h | h
    · simp [h]
    · have hq2 := sub_nonneg.mpr h
      positivity

/-- The pairing exponent has smaller curvature than the overlap rate function. See `lem:gap`. -/
theorem strictGap (q z : ℝ) (hq : q = 1 ∨ 2 ≤ q) (hz : 0 < z) :
    curvature q (mean q z) < 1 / variance q z := by
  obtain ⟨hv, h1, h2⟩ := tilt q z hq hz
  have hq0 : 0 < q := by rcases hq with h | h <;> linarith
  let x := mean q z
  let v := variance q z
  have hpos : 0 < x * (2-x) := by change 0 < mean q z * (2-mean q z); linarith
  have hx : 0 < x := by nlinarith [sq_nonneg x]
  have hy : 0 < 2-x := pos_of_mul_pos_right hpos hx.le
  have hz' : 0 < q-2+x := by
    have hh := (div_pos_iff_of_pos_right hq0).mp (hv.trans_le h2)
    exact pos_of_mul_pos_right hh hy.le
  have hf : 1/x + 1/(2-x) < 1/v := by
    change 0 < v at hv
    change v < x*(2-x)/2 at h1
    field_simp
    linarith
  have hg : 1/(2-x) + 1/(q-2+x) ≤ 1/v := by
    change 0 < v at hv
    change v ≤ (2-x)*(q-2+x)/q at h2
    have hm := (le_div_iff₀ hq0).mp h2
    field_simp
    linarith
  change (1/x + 2/(2-x) + 1/(q-2+x))/2 < 1/v
  rw [show (2:ℝ)/(2-x) = 1/(2-x) + 1/(2-x) by ring]
  linarith only [hf, hg]

end EvenFactors
