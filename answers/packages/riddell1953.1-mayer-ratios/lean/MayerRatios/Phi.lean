module

public import MayerRatios.PhiMax
public import MayerRatios.PhiCompare
public import MayerRatios.PhiStrict

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation

/-- Rods are exactly the interactions for which the uniform comparison is optimal. -/
theorem optimalProfile {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {H : ℝ} (hH : 0 < H) :
    radius f * responseProfile (H/mass f) ≤ limitingRadius f H ∧
    (radius f * responseProfile (H/mass f) = limitingRadius f H ↔
      d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
        f x = if |x i| < mass f / 2 then (1:ℝ) else 0) := by
  obtain ⟨w,hw,_,he,hmax⟩ := maximumProfile (div_pos hH (show 0 < mass f from hf.pos))
  rw [← he]
  have hl : radius f * responseFactor (H/mass f) w ≤ limitingRadius f H := by
    rw [responseFactor,← mul_assoc]
    exact Extreme.universal hd hf hH.le hw
  refine ⟨hl,fun hh => ?_,?_⟩
  · apply (rodEquality hd hf).1.mp
    apply le_antisymm _ (initialGrowth hd hf).2.2
    by_contra! hu
    exact (Extreme.strict_point hd hf hH hw (strictProfile hd hf hu)).ne hh
  · rintro ⟨rfl,h⟩
    obtain ⟨y,hy,hy',_⟩ := criticalPoint hd hf hH
    obtain ⟨v,hv,hv'⟩ := Extreme.rod_point hf (h 0) hy H
    apply le_antisymm hl
    rw [←hy',hv']
    refine mul_le_mul_of_nonneg_left ?_ (radius_pos hf).le
    by_cases hvw : v = w
    · rw [hvw]
    exact (hmax v hv hvw).le

end
end MayerRatios
