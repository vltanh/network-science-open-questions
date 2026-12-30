module

public import Pitch.Defs

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Pitch


private lemma oneEdge (a b f x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : -b ≤ f ∧ f ≤ a) : x*f ≤ charge a b x := by
  unfold charge
  by_cases hp : 0 ≤ f
  · exact le_trans (mul_le_mul (le_max_left x 0) hf.2 hp (le_max_right _ _))
      (by rw [mul_comm _ a]; exact le_add_of_nonneg_right (mul_nonneg hb (le_max_right _ _)))
  · have h : 0 ≤ -f := by linarith
    have h' : -f ≤ b := by linarith [hf.1]
    rw [show x*f = (-x)*(-f) by ring]
    exact le_trans (mul_le_mul (le_max_left (-x) 0) h' h (le_max_right _ _))
      (by rw [mul_comm _ b]; exact le_add_of_nonneg_left (mul_nonneg ha (le_max_right _ _)))

/-- Terminal price times net inflow is bounded by the price differences. See `lem:weak`. -/
theorem weakDual {V E : Type} [Fintype V] [Fintype E]
    (u v : E → V) (p : V → ℝ) (a b f : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hf : ∀ e, -b e ≤ f e ∧ f e ≤ a e) :
    ∑ i, p i * delivery u v f i ≤ bill a b (fun e => p (v e) - p (u e)) := by
  unfold delivery bill
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  have h : (∑ i, p i * ((if v e = i then f e else 0) -
      (if u e = i then f e else 0))) = (p (v e) - p (u e)) * f e := by
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    simp [sub_mul]
  rw [h]
  exact oneEdge _ _ _ _ (ha e) (hb e) (hf e)

end Pitch
