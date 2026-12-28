module

public import Isolation.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Isolation

variable {V : Type} [Fintype V]

/-- Outside degrees determine the number of attachment slots. See `lem:balance`. -/
theorem balance {V : Type} [Fintype V] (d : V → ℝ)
    (h : ∀ i, d i = 1 ∨ 2 ≤ d i) :
    slots d + excess d = leaves d := by
  unfold slots excess leaves
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h i with hi | hi
  · norm_num [hi]
  · have hne : d i ≠ 1 := by linarith
    rw [ite_eq_right hne, max_eq_left (by linarith : 0 ≤ d i - 2)]
    ring

/-- Compare source and target mass by summing the move matrix. See `lem:transport`. -/
theorem transport {U V : Type} [Fintype U] [Fintype V]
    (p : U → ℝ) (q : V → ℝ) (f : U → V → ℝ) (a b : ℝ)
    (hf : ∀ i, a * p i ≤ ∑ j, f i j)
    (hr : ∀ j, (∑ i, f i j) ≤ b * q j) :
    a * (∑ i, p i) ≤ b * ∑ j, q j := by
  rw [mul_sum, mul_sum]
  refine le_trans (sum_le_sum (fun i _ => hf i)) ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => hr j

/-- Moving a degree two vertex into the core gives a uniform gain. See `lem:split`. -/
theorem splitGain (a h w L e : ℝ) (hw : 1 ≤ w) (ha : 0 ≤ a)
    (he : 0 < e) (hh : 2*e*(a+1) + 1 ≤ 2*h)
    (hl : 2*L*(1+e) ≤ e*w/2) :
    (1+e/2)*(a+1)*(2*(w-1)) ≤ (w-2*L)*(2*(h+a)+1) := by
  have hx : 0 ≤ w-2*L := by
    apply nonneg_of_mul_nonneg_left _ (by linarith : 0 < 1+e)
    nlinarith [mul_nonneg he.le (show 0 ≤ w by linarith)]
  have h₁ := mul_le_mul_of_nonneg_left hh hx
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ a+1 by linarith)
  nlinarith only [h₁, h₂, ha, he, mul_nonneg he.le ha]

/-- Sampling cancels the size factors from promoting a fixed set. See `lem:sample`. -/
theorem sample (w n k p x : ℝ) (t : ℕ) (hw : 0 < w) (hn : 0 < n)
    (hk : 0 ≤ k) (hp : p ≤ (w/n)^t * x) :
    n^t * (k/w)^t * p ≤ k^t * x := by
  refine le_trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ n^t * (k/w)^t)) ?_
  apply le_of_eq
  rw [← mul_assoc, ← mul_pow, ← mul_pow]
  field_simp

end Isolation
