module

public import ExcursionPoisson.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcursionPoisson



/-- A shift of a centered square has mean equal to the squared shift. See `lem:square`. -/
theorem signedSquare (s : Finset ℕ) (p z : ℕ → ℝ) (a k : ℝ)
    (hp : ∑ i ∈ s, p i = 1)
    (hm : ∑ i ∈ s, p i * z i = a)
    (hv : ∑ i ∈ s, p i * (z i-a)^2 = a) :
    (∑ i ∈ s, p i * ((z i+k-a)^2 - a)) = k^2 := by
  have hd (i : ℕ) : p i * ((z i+k-a)^2 - a) =
      p i * (z i-a)^2 + (p i * z i)*(2*k) + p i * (k^2 - 2*k*a - a) := by ring
  simp_rw [hd]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hp, hm, hv]
  ring

/-- A clipped test transfers a one-sided moment bound. See `lem:clip`. -/
theorem clipping (s : Finset ℕ) (p q z : ℕ → ℝ) (c : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hz : ∀ i ∈ s, 0 ≤ z i) (hc : 0 ≤ c) :
    (∑ i ∈ s, q i * min c (z i)) - (∑ i ∈ s, p i * z i) ≤
      c * ∑ i ∈ s, |p i - q i| := by
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (min_le_right c (z i)) (hp i hi)
  have ha := mul_le_mul_of_nonneg_right (neg_le_abs (p i - q i))
    (le_min hc (hz i hi))
  have hb := mul_le_mul_of_nonneg_right (min_le_left c (z i)) (abs_nonneg (p i-q i))
  linarith

end ExcursionPoisson
