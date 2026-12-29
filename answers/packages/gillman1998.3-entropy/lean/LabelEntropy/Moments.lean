module

public import LabelEntropy.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelEntropy

variable {V : Type}

private theorem cell (p a b c : ℝ) (hp : 0 ≤ p) (ha : 0 < a) (hb : 0 < b)
    (hc : p ≤ a * c) :
    p * Real.exp |Real.log p - Real.log (a * b)| ≤ p * (c / b) + a * b := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    simp [mul_nonneg ha.le hb.le]
  rw [← Real.log_div h.ne' (mul_pos ha hb).ne']
  have hle : p / (a * b) ≤ c / b := by
    field_simp
    linarith
  by_cases h' : 0 ≤ Real.log (p / (a * b))
  · rw [abs_of_nonneg h', Real.exp_log (by positivity)]
    exact (mul_le_mul_of_nonneg_left hle hp).trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_of_neg (lt_of_not_ge h'), Real.exp_neg, Real.exp_log (by positivity),
      show p * (p / (a * b))⁻¹ = a * b by field_simp]
    exact le_add_of_nonneg_left (mul_nonneg hp ((by positivity : 0 ≤ p / (a * b)).trans hle))

/-- Bound an exponential moment by the mass of a conditional envelope. See `lem:interface`. -/
theorem interfaceMoment {X Y : Type} [Fintype X] [Fintype Y]
    (p : X → Y → ℝ) (a : X → ℝ) (b c : Y → ℝ)
    (hp : ∀ x y, 0 ≤ p x y) (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (hu : ∑ x, a x = 1) (hv : ∑ y, b y = 1) (hy : ∀ y, ∑ x, p x y = b y)
    (hc : ∀ x y, p x y ≤ a x * c y) :
    ∑ y, ∑ x, p x y * Real.exp |Real.log (p x y) - Real.log (a x * b y)| ≤
      (∑ y, c y) + 1 := by
  calc
    _ ≤ ∑ y, (c y + b y) := by
      refine sum_le_sum fun y _ ↦ ?_
      apply (sum_le_sum (s := univ) fun x _ ↦
        cell _ _ _ _ (hp x y) (ha x) (hb y) (hc x y)).trans_eq
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hy y, hu]
      have h := hb y
      field_simp
    _ = _ := by rw [sum_add_distrib, hv]

private theorem square (z L : ℝ) :
    z ^ 2 ≤ 2 * L ^ 2 + 8 * Real.exp |z| * (Real.exp L)⁻¹ := by
  have ha : |z| ≤ L + 2 * Real.exp ((|z| - L) / 2) := by
    linarith [Real.add_one_le_exp ((|z| - L) / 2)]
  have he : Real.exp |z| * (Real.exp L)⁻¹ = Real.exp ((|z| - L) / 2) ^ 2 := by
    rw [← div_eq_mul_inv, ← Real.exp_sub, sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc 8, he, ← sq_abs]
  apply ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ha)).mpr ha).trans
  nlinarith [sq_nonneg (L - 2 * Real.exp ((|z| - L) / 2))]

/-- Convert an exponential moment into a uniform second moment. See `lem:moment`. -/
theorem secondMoment {X : Type} [Fintype X] (p f : X → ℝ) (L : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hl : 1 ≤ L)
    (he : ∑ x, p x * Real.exp |f x| ≤ Real.exp L) :
    ∑ x, p x * f x ^ 2 ≤ 16 * L ^ 2 := by
  calc
    _ ≤ ∑ x, (p x * (2 * L ^ 2) + 8 * (p x * Real.exp |f x|) * (Real.exp L)⁻¹) := by
      refine sum_le_sum fun x _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (square (f x) L) (hp x)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, hs]
      have h := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (Real.exp_pos L).le)
      rw [mul_inv_cancel₀ (Real.exp_pos L).ne'] at h
      nlinarith

end LabelEntropy
