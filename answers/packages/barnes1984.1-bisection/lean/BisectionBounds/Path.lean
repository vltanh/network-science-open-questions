module

public import BisectionBounds.Test

@[expose] public section
open Finset
noncomputable section

namespace BisectionBounds

open Real

private lemma cancels (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ)
    (hf : ∀ t, f (t + π) = -f t) :
    ∑ j ∈ range (2 * m), f (j * (π / m)) = 0 := by
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  have h : ((m + i : ℕ) : ℝ) * (π / m) = i * (π / m) + π := by
    push_cast
    field_simp
    ring
  rw [h, hf, add_neg_cancel]

private lemma chord (a b : ℝ) :
    (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 ≤ (a - b) ^ 2 := by
  have h := one_sub_sq_div_two_le_cos (x := a - b)
  rw [cos_sub] at h
  linarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]

/-- Consecutive points of a regular polygon bound the path LP. See `thm:path`. -/
theorem pathCap (m : ℕ) (B : ℝ) (hm : 0 < m)
    (hb : BelowRows (2 * m) (pathEnergy (2 * m)) B) :
    2 * (m : ℝ) * B ≤ Real.pi ^ 2 := by
  let t := π / m
  let x : Vec := fun i => cos (i * t)
  let y : Vec := fun i => sin (i * t)
  have hc : Circle (2 * m) x y := by
    refine ⟨fun i _ => ?_, cancels m hm cos cos_add_pi, cancels m hm sin sin_add_pi⟩
    exact (add_comm _ _).trans (sin_sq_add_cos_sq _)
  have hbound := circleTest m (pathEnergy (2 * m)) B x y hm
    (by simp [pathEnergy]) hb hc
  have he : pathEnergy (2 * m) x + pathEnergy (2 * m) y ≤
      (2 * m : ℝ) * t ^ 2 := by
    unfold pathEnergy
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ range (2 * m - 1), t ^ 2 := by
        apply sum_le_sum
        intro i _
        have h := chord (i * t) (((i + 1 : ℕ) : ℝ) * t)
        rw [show i * t - ((i + 1 : ℕ) : ℝ) * t = -t by push_cast; ring, neg_sq] at h
        exact h
      _ ≤ (2 * m : ℝ) * t ^ 2 := by
        rw [sum_const, nsmul_eq_mul, card_range]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast Nat.sub_le (2 * m) 1
  have hm' : 0 < (m : ℝ) := by positivity
  have hid : (m : ℝ) * (2 * m * t ^ 2) = 2 * π ^ 2 := by
    unfold t
    field_simp
  linarith [mul_le_mul_of_nonneg_left (hbound.trans he) hm'.le]

end BisectionBounds
