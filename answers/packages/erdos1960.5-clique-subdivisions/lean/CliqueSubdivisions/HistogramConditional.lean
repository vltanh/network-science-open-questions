module

public import CliqueSubdivisions.HistogramLaw

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Histogram

variable {s R u : ℕ} {α z : ℝ}

lemma tilt_nonneg (R : ℕ) (hα : 0 < α) (hz : 0 < z) (i : Fin R) : 0 ≤ tiltRates R α z i := by
  unfold tiltRates coeff
  positivity

/-- Joint conditioning is reweighting by the low-count likelihoods. -/
private lemma conditioned_common (R : ℕ) (hu : u ≤ s) (hα : 0 < α) (hz : 0 < z) :
    ∃ c : ℝ, ∀ y, c * conditionedMass s R u y = poissonVector (tiltRates R α z) y *
      (ratio α (s-u+extra y) * lowLikelihood (α*z/3) u (surplus y)) := by
  let e := Real.exp (-(∑ j, tilted R α z j))
  let b := α*z/3
  let den := (s.factorial:ℝ) * poissonAtom α ⌊α⌋₊ * poissonAtom b ⌊b⌋₊
  have hw := weight_pos R hu
  have hb : 0 < b := by unfold b; positivity
  have hm := atom_pos hα ⌊α⌋₊
  have hn := atom_pos hb ⌊b⌋₊
  have hf : 0 < (s.factorial:ℝ) := by positivity
  have hd : 0 < den := by unfold den; positivity
  refine ⟨e * (α^s * z^u * weight s R u) / den, fun y => ?_⟩
  have hs : e * (α^s * z^u * weight s R u) / den * conditionedMass s R u y =
      e * (α^s * z^u * rawMass s R u y) / den := by
    change _ * (rawMass s R u y / weight s R u) = _
    field_simp
  rw [hs]
  unfold e
  rw [completion_law α z hu y, lowLikelihood]
  split
  · unfold ratio den
    change (s.factorial:ℝ) * (poissonAtom α _ * (poissonAtom b _ * _)) /
      (s.factorial * poissonAtom α _ * poissonAtom b _) =
      _ * (_ / _ * (poissonAtom b _ / poissonAtom b ⌊b⌋₊))
    field_simp
  · rw [zero_div, mul_zero, mul_zero]

private lemma error_add (p a b x y : ℝ) (hp : 0 ≤ p) (ha : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hx : 1-a ≤ x) (hy : 1-b ≤ y) :
    p * (a*b) ≤ p ∧ p - p * (a*b) ≤ p*x + p*y := by
  refine ⟨mul_le_of_le_one_right hp ((mul_le_of_le_one_left hb ha).trans hb'), ?_⟩
  rw [← mul_add, ← mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ hp
  linarith only [hx, hy, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb')]

lemma conditioned_bound (R : ℕ) (hu : u ≤ s) (hα : 0 < α) (hz : 0 < z) :
    variation (conditionedMass s R u) (poissonVector (tiltRates R α z)) ≤
      tiltCost s R u α z := by
  obtain ⟨c,hc⟩ := conditioned_common R hu hα hz
  unfold tiltCost
  refine variation_loss (vector_sum _) (conditioned_sum R hu) (conditioned_nonneg R hu) c
    ((shift_sum _ _ _ _).add (shift_sum _ _ _ _)) ?_
  intro y
  rw [hc]
  have h₀ := ratio_bounds hα (s-u+extra y)
  have h₁ := low_bounds (show 0 < α*z/3 by positivity) u (surplus y)
  refine error_add _ _ _ _ _ (vector_nonneg (tilt_nonneg R hα hz) y)
    h₀.1 h₁.1 h₁.2.1 ?_ ?_
  · simpa only [Nat.cast_add, Nat.cast_sub hu, extra, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_one] using h₀.2
  · simpa only [surplus, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      neg_mul, sum_neg_distrib, sub_eq_add_neg] using h₁.2.2

end Histogram

theorem conditioned_histogram (s R u : ℕ) (α z : ℝ) (hu : u ≤ s) (hα : 0 < α) (hz : 0 < z) :
    HasSum (conditionedMass s R u) 1 ∧
      variation (conditionedMass s R u) (poissonVector (tiltRates R α z)) ≤
        tiltCost s R u α z := by
  exact ⟨Histogram.conditioned_sum R hu, Histogram.conditioned_bound R hu hα hz⟩

end

end CliqueSubdivisions
