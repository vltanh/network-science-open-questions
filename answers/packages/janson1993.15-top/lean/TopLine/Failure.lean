module

public import TopLine.Moment

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopLine


/-- Bounding the probability that fewer than two vertices appear. See `lem:dirty`. -/
theorem dirty (m v u w : ℝ) (hm : 1 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m)
    (ha : 0 ≤ u) (hb : 0 ≤ w) :
    (one m v*u + v^2*w) / (two m + one m v*u + v^2*w) ≤ 10*(u+w) := by
  have m0 : 0 < m := by linarith
  have hc : 0 < two m := by unfold two; positivity
  have hx : 0 ≤ one m v := by unfold one; positivity
  have h1 : one m v ≤ 10*two m := by unfold one two; nlinarith
  have h2 : v^2 ≤ 10*two m := by unfold two; nlinarith
  have h3 : 0 ≤ one m v*u + v^2*w := by positivity
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right h1 ha, mul_le_mul_of_nonneg_right h2 hb,
    mul_nonneg (add_nonneg ha hb) h3]

private theorem rateDiff (r m : ℝ) (hr : 1 ≤ r) (hm : r ≤ m) (hu : m ≤ 3*r) :
    0 ≤ hazard m - hazard (3*r) ∧ hazard m - hazard (3*r) ≤ 2*(3*r-m)/r^3 := by
  have r0 : 0 < r := by linarith
  have m0 : 0 < m := by linarith
  have h1 : r^2 ≤ two m := by unfold two; nlinarith
  have h2 : 9*r^2 ≤ two (3*r) := by unfold two; nlinarith
  have hm0 : 0 < two m := by unfold two; positivity
  have hr0 : 0 < two (3*r) := by unfold two; positivity
  have he : hazard m - hazard (3*r) =
      (3*r-m) * (5*(3*r+m+3)/(4*two m*two (3*r))) := by
    unfold hazard
    field_simp
    unfold two
    ring
  rw [he]
  constructor
  · exact mul_nonneg (by linarith) (by positivity)
  · rw [show 2*(3*r-m)/r^3 = (3*r-m)*(2/r^3) by ring]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h3 := mul_le_mul h1 h2 (by positivity) hm0.le
    linarith [mul_le_mul_of_nonneg_right (show 3*r+m+3 ≤ 9*r by linarith)
      (show 0 ≤ r^3 by positivity), show 0 ≤ r^4 by positivity]

/-- Comparing the failure probability with the leading term. See `lem:hazard`. -/
theorem hazardBound (r m D u : ℝ) (hr : 1 ≤ r) (hm : r ≤ m) (hu : m ≤ 3*r)
    (hD : two m ≤ D) (ha : 0 ≤ u) :
    |(5/4 + u/2)/D - hazard (3*r)| ≤
      5/(4*r^2) * ((D-two m)/D) + u/(2*r^2) + 2*(3*r-m)/r^3 := by
  have r0 : 0 < r := by linarith
  have h1 : r^2 ≤ two m := by unfold two; nlinarith
  have hm0 : 0 < two m := lt_of_lt_of_le (by positivity) h1
  have D0 : 0 < D := hm0.trans_le hD
  obtain ⟨hl,hg⟩ := rateDiff r m hr hm hu
  have h2 : hazard m ≤ 5/(4*r^2) := by
    unfold hazard
    gcongr
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (D-two m)/D from div_nonneg (by linarith) D0.le)
  have h4 : u/(2*D) ≤ u/(2*r^2) := by
    have hd : r^2 ≤ D := h1.trans hD
    gcongr
  have h5 : 0 ≤ hazard m := by unfold hazard; positivity
  have h6 : 0 ≤ hazard m * ((D-two m)/D) :=
    mul_nonneg h5 (div_nonneg (by linarith) D0.le)
  have e : (5/4 + u/2)/D - hazard (3*r) =
      (hazard m - hazard (3*r)) - hazard m * ((D-two m)/D) + u/(2*D) := by
    unfold hazard
    have hr0 : 0 < two (3*r) := by unfold two; positivity
    field_simp
    ring
  rw [e]
  apply abs_le.mpr
  constructor <;> linarith [show 0 ≤ u/(2*D) by positivity]

end TopLine
