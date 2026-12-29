module

public import TraceSums.Loss

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TraceSums

variable {V : Type}

/-- Additional length charged twice on repeated edges. See `lem:subdivision`. -/
theorem subdividing {V : Type} (s : Finset V) (m l : V → ℕ)
    (h : ∀ i ∈ s, 2 ≤ m i) :
    2 * ∑ i ∈ s, l i ≤ ∑ i ∈ s, m i * l i := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right (l i) (h i hi)

/-- Combine the walk growth and label counts. See `lem:weight`. -/
theorem weightedCost (q ρ R : ℝ) (m k a : ℕ)
    (hq : 0 ≤ q) (hr : 0 ≤ ρ) (hR : 1 ≤ R)
    (hs : q ≤ R^2) (ht : ρ ≤ R) (ha : m + 2*a ≤ k) :
    ρ^m * q^a ≤ R^k := by
  calc
    _ ≤ R^m * (R^2)^a :=
      mul_le_mul (pow_le_pow_left₀ hr ht _) (pow_le_pow_left₀ hq hs _)
        (pow_nonneg hq _) (pow_nonneg (by linarith) _)
    _ = R^(m+2*a) := by rw [pow_add, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hR ha

/-- Geometric majorant for the regularized type sum. See `lem:normal`. -/
theorem normalBound {V : Type} (W : ℕ → Finset V) (u : ℕ → V → ℝ)
    (C ρ R : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ ρ) (hR : 0 ≤ R) (ht : ρ*R < 1)
    (hw : ∀ n, ((W n).card : ℝ) ≤ C*ρ^n)
    (hu : ∀ n x, x ∈ W n → |u n x| ≤ C*R^n) :
    Summable (fun n => ∑ x ∈ W n, |u n x|) := by
  have ht' := (summable_geometric_of_lt_one (mul_nonneg hr hR) ht).mul_left (C^2)
  refine Summable.of_nonneg_of_le (fun n => sum_nonneg fun _ _ => abs_nonneg _) ?_ ht'
  intro n
  calc
    _ ≤ ∑ _ ∈ W n, C*R^n := sum_le_sum (hu n)
    _ = ((W n).card : ℝ) * (C*R^n) := by simp
    _ ≤ (C*ρ^n) * (C*R^n) :=
      mul_le_mul_of_nonneg_right (hw n) (mul_nonneg hC (pow_nonneg hR _))
    _ = C^2*(ρ*R)^n := by rw [mul_pow]; ring

end TraceSums
