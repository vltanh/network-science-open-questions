module

public import Occupation.Entropy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Occupation

variable {V : Type}

private theorem tangent (u v c : ℝ) (hu : 0 < u) (hc : 0 < c) (hv : c ≤ v) :
    u * Real.log (u / v) ≤ u - v + (u - v) ^ 2 / c := by
  have hv' : 0 < v := lt_of_lt_of_le hc hv
  calc
    _ ≤ u * (u / v - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hu hv')) hu.le
    _ = u - v + (u - v) ^ 2 / v := by field_simp; ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hc hv) _

/-- Bound the entropy cost of normalizing an affine perturbation of a row. See `lem:cost`. -/
theorem rowCost {X : Type} [Fintype X] (w h : X → ℝ) (a t c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1) (ha : ∑ i, w i * h i = a)
    (hc : 0 < c) (hv : c ≤ 1 + t * a) (hu : ∀ i, 0 < 1 + t * h i) :
    ∑ i, w i * (1 + t * h i) * Real.log ((1 + t * h i) / (1 + t * a)) ≤
      t ^ 2 / c * ∑ i, w i * (h i - a) ^ 2 := by
  calc
    _ ≤ ∑ i, (t ^ 2 / c * (w i * (h i - a) ^ 2) +
          t * (w i * h i) - t * a * w i) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (tangent _ _ _ (hu i) hc hv) (hw i)).trans_eq ?_
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ha, hone]
      ring

private theorem stationary {X : Type} [Fintype X] (π : X → ℝ) (P : X → X → ℝ)
    (hs : ∀ y, ∑ x, π x * P x y = π y) (g : X → ℝ) :
    ∑ x, π x * act P g x = ∑ x, π x * g x := by
  simp only [act, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_mul, hs y]

private theorem second {X : Type} [Fintype X] (P : X → X → ℝ)
    (hr : ∀ x, ∑ y, P x y = 1) (g : X → ℝ) (x : X) :
    ∑ y, P x y * (g y - act P g x) ^ 2 =
      act P (fun y ↦ g y ^ 2) x - (act P g x) ^ 2 := by
  calc
    _ = ∑ y, (P x y * g y ^ 2 - 2 * act P g x * (P x y * g y)
          + (act P g x) ^ 2 * P x y) := by
      exact sum_congr rfl fun y _ ↦ by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hr x]
      unfold act
      ring

/-- Identify the shift in the Poisson residual with conditional noise. See `lem:flow`. -/
theorem meanShift {X : Type} [Fintype X] (π : X → ℝ) (P : X → X → ℝ) (g : X → ℝ) (t : ℝ)
    (hr : ∀ x, ∑ y, P x y = 1) (hs : ∀ y, ∑ x, π x * P x y = π y) :
    ∑ x, π x * (1 + t * (g x + act P g x)) * (g x - act P g x) = t * noise π P g := by
  unfold noise
  simp_rw [second P hr g]
  calc
    _ = ∑ x, ((π x * g x - π x * act P g x) +
          t * (π x * g x ^ 2 - π x * act P g x ^ 2)) := by
      exact sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
      simp only [mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        stationary π P hs]
      ring

/-- Control each transient spectral mode including the eigenvalue minus one. See `lem:transient`. -/
theorem transient (z b : ℝ) (n : ℕ) (hz : -1 ≤ z) (hb : 0 < b) (hl : z ≤ 1 - b) :
    |∑ k ∈ range n, z ^ k| ≤ 2 / b := by
  have hz' : |z| ≤ 1 := abs_le.mpr ⟨hz, by linarith⟩
  have hp : |z ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hz'
  apply (le_div_iff₀ hb).mpr
  calc
    _ ≤ |∑ k ∈ range n, z ^ k| * |1 - z| := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact le_trans (by linarith : b ≤ 1 - z) (le_abs_self _)
    _ = |1 - z ^ n| := by rw [← abs_mul, geom_sum_mul_neg]
    _ ≤ 2 := by
      obtain ⟨_,_⟩ := abs_le.mp hp
      exact abs_le.mpr ⟨by linarith, by linarith⟩

end Occupation
