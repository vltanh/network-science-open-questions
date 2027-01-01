module

public import Entrance.Drift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Entrance

variable {V : Type} [Fintype V]

private lemma costPoint {z : ℝ} (h : 0 ≤ z) :
    0 ≤ z^2 - z*(1-Real.exp (-z)) ∧ z^2 - z*(1-Real.exp (-z)) ≤ z^3 := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) h]
  · have p : z - 1 + Real.exp (-z) ≤ z^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < z+1 by linarith)
      linarith [expBound z, pow_nonneg h 3]
    linarith [mul_le_mul_of_nonneg_left p h]

/-- The truncated size controls the cubic sum and the linear drift coefficient. See `lem:curvature`. -/
theorem scaleBound (I : Type) [Fintype I] (y : I → ℝ) (q M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : size y ≤ M) :
    (∑ i, (y i)^3) ≤ (1+M)^2*M ∧
    0 ≤ (∑ i, (y i)^2) - q - drift y q 1 ∧
    (∑ i, (y i)^2) - q - drift y q 1 ≤ ∑ i, (y i)^3 := by
  have hp (i : I) (_ : i ∈ univ) : 0 ≤ y i * (min (y i) 1)^2 :=
    mul_nonneg (hy i) (sq_nonneg _)
  have hM : 0 ≤ M := (sum_nonneg hp).trans hs
  have hpw (i : I) : (y i)^3 ≤ (1+M)^2 * (y i * (min (y i) 1)^2) := by
    have hi := hy i
    have h1 : y i ≤ (1+M)*min (y i) 1 := by
      rcases le_total (y i) 1 with h | h
      · rw [min_eq_left h]
        nlinarith
      · have h2 := (single_le_sum hp (mem_univ i)).trans hs
        rw [min_eq_right h] at h2 ⊢
        linarith
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi h1 2) hi]
  constructor
  · have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (1+M))
    unfold size at hh
    rw [mul_sum] at hh
    exact (sum_le_sum fun i _ => hpw i).trans hh
  · unfold drift
    simp only [mul_one, one_mul, sub_sub_sub_cancel_right, ← sum_sub_distrib]
    exact ⟨sum_nonneg fun i _ => (costPoint (hy i)).1,
      sum_le_sum fun i _ => (costPoint (hy i)).2⟩

end Entrance
