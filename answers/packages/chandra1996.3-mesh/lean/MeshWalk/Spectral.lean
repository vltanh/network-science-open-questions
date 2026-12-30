module

public import MeshWalk.Pair

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace MeshWalk


/-- A dual estimate for the horizontal mean yields a strict complementary gap. See `lem:gap`. -/
theorem complementaryGap (a b e δ h r : ℝ)
    (he : 0 ≤ e) (ha : 0 ≤ a)
    (hδ : δ ≤ 1/1000) (hh : h ≤ 65/100) (hr : r ≤ 1/1000)
    (hu : (1-δ)*a^2 ≤ e*(h+r)*a)
    (hv : 2*b^2 ≤ e^2) :
    a^2 + b^2 ≤ 17/18 * e^2 := by
  have hsmall : a ≤ 2*e/3 := by
    rcases ha.eq_or_lt with h0|hpos
    · linarith
    have hab : (1-δ)*a ≤ e*(h+r) := by
      apply le_of_mul_le_mul_right _ hpos
      linarith only [hu]
    linarith only [hab, he, mul_le_mul_of_nonneg_right hδ ha,
      mul_le_mul_of_nonneg_left hh he, mul_le_mul_of_nonneg_left hr he]
  have hsq := (sq_le_sq₀ ha (ha.trans hsmall)).mpr hsmall
  linarith only [hsq, hv]

/-- Absorb the coupling of the lowest modes to the remaining subspace. See `thm:ground`. -/
theorem groundEstimate (m C η A F e X Y : ℝ)
    (hc : 0 ≤ C) (hf : 0 ≤ F)
    (hX : (m-C*m^2)*A^2 ≤ X)
    (hY : -η*A*e ≤ Y)
    (hg : m*F ≤ 17/18*e^2) :
    (m-C*m^2-18*η^2)*(A^2+F) ≤ X + 2*Y + e^2 := by
  linarith only [hX,hY,hg,sq_nonneg (e-18*η*A),
    mul_nonneg (mul_nonneg hc (sq_nonneg m)) hf, mul_nonneg (sq_nonneg η) hf]

end MeshWalk
