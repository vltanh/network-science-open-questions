module

public import StarGap.Compare

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

variable {V : Type}

/-- Compare the simultaneous open probabilities with independent ports. See `lem:cylinders`. -/
theorem cylinders {J : Type} (S : Finset J) (m n : J → ℕ) (r s : ℝ)
    (hs : 0 ≤ s) (hk : ∀ j ∈ S, m j ≤ 4)
    (hd : ∀ j ∈ S, 4 ≤ m j + n j)
    (hp : ∀ j ∈ S, 0 ≤ cyl (m j) 0 (n j) r s) :
    (∏ j ∈ S, cyl (m j) 0 (n j) r s) ≤ r^(∑ j ∈ S, m j) ∧
    ((∀ j ∈ S, m j < 4) → (∏ j ∈ S, cyl (m j) 0 (n j) r s) = r^(∑ j ∈ S, m j)) := by
  rw [← prod_pow_eq_pow_sum]
  constructor
  · apply prod_le_prod₀ hp
    intro j hj
    rw [cylinder]
    by_cases h : n j = 0
    · have hm : m j = 4 := by have := hk j hj; have := hd j hj; omega
      norm_num [h, hm]
      exact hs
    · simp [h]
  · intro h
    apply prod_congr rfl
    intro j hj
    have hn : n j ≠ 0 := by have := h j hj; have := hd j hj; omega
    rw [cylinder]
    simp [hn]

/-- Charge at most two common ports per common edge. See `lem:overlap`. -/
theorem overlap (r z : ℝ) (i j k e : ℕ) (hr : 0 < r) (hr' : r ≤ 1)
    (hz : z ≤ r ^ k) (he : i+j ≤ k+2*e) :
    z / (r^i * r^j) ≤ (1/(r^2))^e := by
  rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  apply (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ r^(2*e))).trans
  rw [← pow_add]
  exact pow_le_pow_of_le_one hr.le hr' he

/-- Expand the first and second moments of a path mixture. See `lem:mixture`. -/
theorem mixture {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j) :
    (∑ x, w x * mix μ Y x) = 1 ∧
    (∑ x, w x * (mix μ Y x)^2) ≤ ∑ i, ∑ j, μ i * μ j * K i j := by
  constructor
  · calc
      _ = ∑ x, ∑ i, μ i * (w x * Y i x) := by
        apply sum_congr rfl
        intro x _
        unfold mix
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_comm]
        simpa only [← mul_sum, hy, mul_one] using hn
  · calc
      _ = ∑ x, ∑ i, ∑ j, μ i * μ j * (w x * (Y i x * Y j x)) := by
        apply sum_congr rfl
        intro x _
        unfold mix
        rw [pow_two, sum_mul, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_sum, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hk i j) (mul_nonneg (hμ _) (hμ _))

end StarGap
