module

public import StarPaths.Phase

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarPaths

variable {V : Type}

/-- Cycle-weight change from path counts to vertex counts. See `lem:weights`. -/
theorem changeWeight (s : Finset ℕ) (j k : ℕ → ℝ)
    (h : ∀ i ∈ s, j i ≠ 0) :
    cycleWeight s k = cycleWeight s j * ∏ i ∈ s, j i / k i := by
  unfold cycleWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hj := h i hi
  rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]
  calc
    _ = (j i)⁻¹ * j i * (k i)⁻¹ * 2⁻¹ := by rw [inv_mul_cancel₀ hj, one_mul]
    _ = _ := by ring

/-- A lower bound for the weighted probability of a boundary hit. See `lem:hit`. -/
theorem hitWeight {V : Type} (s : Finset V) (p k : V → ℝ) (j μ η : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h : ∑ i ∈ s, p i ≤ 1)
    (hh : 1-η ≤ μ*(∑ i ∈ s, p i))
    (hk : ∀ i ∈ s, 0 < k i)
    (he : ∀ i ∈ s, μ*k i - j ≤ η*k i) (hn : 0 ≤ η) :
    1-2*η ≤ ∑ i ∈ s, p i * (j / k i) := by
  calc
    _ ≤ μ*(∑ i ∈ s, p i) - η*(∑ i ∈ s, p i) := by nlinarith
    _ = ∑ i ∈ s, p i * (μ-η) := by rw [← sum_mul, mul_sub]; ring
    _ ≤ _ := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
      exact (le_div_iff₀ (hk i hi)).2 (by nlinarith [he i hi])

end StarPaths
