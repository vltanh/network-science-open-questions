module

public import RankTilt.Swaps

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type}

/-- A bound on the reciprocal sum controls the total surviving weight. See `lem:cover`. -/
theorem cover {V : Type} (s : Finset V) (g : V → ℝ) (D R : ℝ)
    (hg : ∀ i ∈ s, 0 < g i) (hD : ∑ i ∈ s, g i ≤ D)
    (hR : ∑ i ∈ s, 1 / g i ≤ R) :
    (s.card : ℝ)^2 ≤ R * D := by
  have hn : ∀ i ∈ s, 0 ≤ 1 / g i := fun i hi => one_div_nonneg.mpr (hg i hi).le
  have hp : ∀ i ∈ s, 0 ≤ g i := fun i hi => (hg i hi).le
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun _ => (1 : ℝ)) s hn hp
    (fun i hi => by rw [div_mul_cancel₀ _ (hg i hi).ne', one_pow])
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    h.trans (mul_le_mul hR hD (sum_nonneg hp) ((sum_nonneg hn).trans hR))

/-- Compare relative probabilities after restarting. See `thm:normalize`. -/
theorem normalize {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (u C : ℝ)
    (hu : 0 < u) (hC : 0 < C) (h : ∀ v, u ≤ w v ∧ w v ≤ C*u) (x : V) :
    1/C ≤ Fintype.card V * w x / (∑ i, w i) ∧ Fintype.card V * w x / (∑ i, w i) ≤ C := by
  have lo := sum_le_sum (s := univ) (fun i _ => (h i).1)
  have hi := sum_le_sum (s := univ) (fun i _ => (h i).2)
  simp only [sum_const, card_univ, nsmul_eq_mul] at lo hi
  have s : 0 < ∑ i, w i := lt_of_lt_of_le (by positivity) lo
  constructor
  · rw [div_le_div_iff₀ hC s]
    have hx := mul_le_mul_of_nonneg_left (h x).1
      (show (0:ℝ) ≤ Fintype.card V by positivity)
    linarith [mul_le_mul_of_nonneg_left hx hC.le]
  · rw [div_le_iff₀ s]
    have hx := mul_le_mul_of_nonneg_left (h x).2
      (show (0:ℝ) ≤ Fintype.card V by positivity)
    linarith [mul_le_mul_of_nonneg_left lo hC.le]

end RankTilt
